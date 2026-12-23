#!/usr/bin/env python3
# SPDX-License-Identifier: AGPL-3.0-or-later
# Forked from v2.0.0 of github.com/JesseNaser/DuoBreak
"""If using KeePassXC / KeeWeb to edit the DB, use unique entries and close before using this script."""

import argparse, base64, getpass, hashlib, json, os, re, sys, time
from contextlib import closing, contextmanager, suppress
from datetime import datetime, timezone
from email.utils import format_datetime
from functools import partial
from io import BytesIO
from pathlib import Path
from threading import Event, Thread
from types import SimpleNamespace
from urllib.parse import urlencode, urlsplit
from warnings import catch_warnings, filterwarnings, simplefilter

import portalocker, pyotp
from atomicreplace import DirectorySyncError, atomic_open
from construct import ConstructError
from keyring.errors import PasswordDeleteError
from lxml.etree import XMLSyntaxError
from pykeepass import PyKeePass, create_database
from pykeepass.entry import Entry
from pykeepass.exceptions import CredentialsError, HeaderChecksumError, PayloadChecksumError

def import_dashboard():
  """Import what only the dashboard uses, as it would slow the start of the -p and -k actions."""
  global requests, launch, SHA512, RSA, pkcs1_15, PromptSession, history, terminal_input, output, get_typeahead
  global KeyBindings, Keys, FormattedTextControl, HSplit, Window, is_dumb_terminal, Choice, select
  import requests
  from click import launch
  from Crypto.Hash import SHA512
  from Crypto.PublicKey import RSA
  from Crypto.Signature import pkcs1_15
  from prompt_toolkit import PromptSession, history, input as terminal_input, output
  from prompt_toolkit.input.typeahead import get_typeahead
  from prompt_toolkit.key_binding import KeyBindings
  from prompt_toolkit.keys import Keys
  from prompt_toolkit.layout import FormattedTextControl, HSplit, Window
  from prompt_toolkit.utils import is_dumb_terminal
  from questionary import Choice, select

filterwarnings("ignore", message=".*-bit OTP secret")  # sites choose their TOTP secrets, so pyotp's note that one is short helps nobody
ERRORS = (CredentialsError, getpass.GetPassWarning, AttributeError, LookupError, OSError, OverflowError, TypeError, ValueError)
DEFAULT_VAULT = Path(__file__).with_name("vault.kdbx")
TRANSACTIONS = "/push/v2/device/transactions"
DUO_HOST = r"[0-9a-f]+\.duosecurity\.com"  # after the "m-" of activation links and the "api-" of API hosts

class DuoError(ValueError): pass

def require(condition, message, error=ValueError):
  if not condition: raise error(message)

# Vault

def write_vault(path, database, snapshot=None):
  try:
    with suppress(DirectorySyncError), atomic_open(path, "wb", permissions=0o600, allow_hardlinks=True,
                                                   durability="full" if os.name == "posix" else "data") as staged:
      database.save(staged)
      require((path.read_bytes() if path.exists() else None) == snapshot, "The KDBX file changed while it was open.", OSError)
  except ConstructError: raise ValueError("Could not encode the KDBX database.") from None

@contextmanager
def open_vault(path, password):
  """Lock the vault, then yield its database, its root entries (None for duplicate titles), and a save function."""
  try:
    with portalocker.Lock(f"{path}.localduo.lock", mode="a+b", timeout=5, opener=partial(os.open, mode=0o600)):
      snapshot, entries = path.read_bytes(), {}
      database = PyKeePass(BytesIO(snapshot), password=password)
      for entry in database.root_group.entries:
        if name := entry.title: entries[name] = None if name in entries else entry
      yield database, entries, partial(write_vault, path, database, snapshot)
  except portalocker.exceptions.LockException: raise OSError("The vault is already in use.") from None
  except (HeaderChecksumError, PayloadChecksumError, ConstructError, XMLSyntaxError):
    raise ValueError("Could not open the KDBX database. Check its format.") from None

def named_entry(entries, name):
  require((entry := entries.get(name)) is not None, f"No unique root entry named {name!r}.")
  return entry

def check_title(entries, title):
  require(title.strip() and title not in entries, "Use a unique, nonempty root entry title.")

def entry_record(entry):
  if (text := entry.get_custom_property("LocalDuo")) is None: return {"totp_uri": uri} if (uri := entry.otp) else None
  with suppress(ValueError):
    if isinstance(record := json.loads(text), dict): return record
  return {}

def put_duo(entry, record):
  entry.set_custom_property("LocalDuo", json.dumps(record, separators=(",", ":")), protect=True)

def printable(text): return "".join(filter(str.isprintable, str(text)))

def view(name, entry):
  record = entry_record(entry)
  response = (record or {}).get("response")
  organization = printable(entry.username or (response.get("customer_name") if isinstance(response, dict) else None) or "")
  hidden = "hidden" in map(str.lower, entry.tags or [])
  label = name + (f" ({organization})" if organization else "") + " [hidden]" * hidden
  return SimpleNamespace(record=record, organization=organization, hidden=hidden, label=label)

def views(entries): return {name: view(name, entry) for name, entry in entries.items() if entry is not None}

def add_entry(vault, name, record, organization):
  """Add a root entry. An empty record adds nothing, and only checks that the entry is acceptable and the vault can be saved."""
  with open_vault(*vault) as (database, entries, save):
    if uri := record.get("totp_uri"): otp_for(record)
    check_title(entries, name)
    # Unlike PyKeePass.add_entry, this accepts titles containing double quotes.
    database.root_group.append(entry := Entry(title=name, username=organization, otp=uri, kp=database))
    if not record: entry.delete()
    elif not uri: put_duo(entry, record)
    save()

def vault_credential(path, action, *value):
  try:
    from keyring.backends.Windows import WinVaultKeyring
    backend = WinVaultKeyring()
    backend.persist = "local machine"
    digest = hashlib.sha256(os.fsencode(os.path.normcase(path))).hexdigest()
    return getattr(backend, action)(f"LocalDuoStorage KDBX {digest}", "master", *value)
  except PasswordDeleteError: return None
  except Exception:
    if action != "get_password": raise OSError("Windows Credential Manager is unavailable.") from None

# Passcodes

def otp_for(record):
  if "totp_uri" in record:
    parts = urlsplit(record["totp_uri"])
    require(parts.path[1:] and not parts.fragment, "Unsupported TOTP URI or settings")
    # Only the settings matter here, so tolerate label mismatches and lowercase algorithms.
    query = re.sub(r"(?<=algorithm=)\w+", lambda match: match[0].upper(), parts.query)
    otp = pyotp.parse_uri(parts._replace(netloc=parts.netloc.lower(), path="/key", query=query).geturl())
    require(type(otp) is pyotp.TOTP and otp.interval > 0, "Unsupported TOTP URI or settings")
    return otp
  response = record["response"]
  seed, timed = response["hotp_secret"], response.get("use_totp", False)
  require(seed and type(timed) is bool, "Invalid Duo passcode settings")
  encoded = base64.b32encode(seed.encode("ascii")).decode("ascii")
  if timed: return pyotp.TOTP(encoded)
  counter = record.get("hotp_counter", 0)
  require(type(counter) is int and 0 <= counter < 2**64 - 1, "Invalid HOTP counter")
  return pyotp.HOTP(encoded, initial_count=counter + 1)

def totp_code(otp):
  step = int(time.time()) // otp.interval
  return otp.generate_otp(step), (step + 1) * otp.interval

def issue_code(entry):
  """Return the entry's passcode, and whether it advanced a HOTP counter that must be saved before the code is shown."""
  try:
    otp = otp_for(record := entry_record(entry) or {})
    if isinstance(otp, pyotp.TOTP): return totp_code(otp)[0], False
    code = otp.at(0)
  except ERRORS: raise ValueError("Passcodes are unavailable for that entry.") from None
  put_duo(entry, dict(record, hotp_counter=otp.initial_count))
  return code, True

# Duo

def activation_target(url):
  match = re.fullmatch(rf"(?i:https://m-({DUO_HOST}))/activate/([A-Za-z0-9_-]+)", url, re.ASCII)
  require(match, "Invalid Duo activation URL.")
  return match[2], f"api-{match[1].lower()}"

def duo_json(method, url, *, verified=False, http=None, **options):
  try:
    response = (http or requests).request(method, url, timeout=(5, 30), allow_redirects=False, **options)
    status = response.status_code
    failure = "Duo redirected the request." if status < 400 else f"Duo returned HTTP {status}."
    require(status < 300 or verified and status == 400, failure, DuoError)
    reply = response.json()
  except requests.RequestException as error: raise DuoError(f"Duo request failed ({type(error).__name__}).") from None
  require(isinstance(reply, dict), "Invalid Duo response.", DuoError)
  require(status != 400 or reply.get("stat") == "FAIL" and str(reply.get("code")) == "40032", failure, DuoError)
  return reply

def activate(code, host):
  key = RSA.generate(2048)
  public = key.publickey().export_key().decode("ascii")
  headers = {"User-Agent": "DuoMobileApp/4.117.1 (arm64; iOS 26.6); Client: Foundation",
             "Accept": "*/*", "Accept-Language": "en-us"}
  data = dict(app_id="com.duosecurity.DuoMobile", app_version="4.117.1", ble_status="allowed",
              build_version="23G71", customer_protocol="1", device_name="iPhone", jailbroken="false",
              language="en", manufacturer="Apple", model="arm64", notification_status="not_determined",
              passcode_status="true", pkpush="rsa-sha512", platform="iOS", pubkey=public, region="US",
              security_patch_level="", touchid_status="true", version="26.6")
  reply = duo_json("POST", f"https://{host}/push/v2/activation/{code}", headers=headers, data=data).get("response")
  require(isinstance(reply, dict), "Duo rejected the request.", DuoError)
  return dict(code=code, host=host, response=reply, pubkey=public, privkey=key.export_key().decode("ascii"))

def push_keys(rows):
  result = {}
  for name, row in rows.items():
    if (key := row.record) is None or "totp_uri" in key: continue
    try:
      host, akey, pkey = key["host"], key["response"]["akey"], key["response"]["pkey"]
      private = RSA.import_key(key["privkey"])
      require(re.fullmatch(f"api-{DUO_HOST}", host, re.I | re.ASCII) and private.has_private()
              and all(re.fullmatch(r"[A-Za-z0-9._~-]{1,512}", token) for token in (akey, pkey)), "")
      result[name] = host, akey, pkey, private
    except ERRORS: print(f"[{name}] Invalid Duo Mobile Push data.")
  return result

def signed_push(key, ident=None, verification=None, http=None):
  host, akey, pkey, private = key
  method, path = ("GET", TRANSACTIONS) if ident is None else ("POST", f"{TRANSACTIONS}/{ident}")
  date = format_datetime(datetime.now(timezone.utc))
  headers = {"x-duo-date": date, "host": host}
  data = dict(akey=akey, fips_status="1", hsm_status="true", pkpush="rsa-sha512")
  if ident is not None: headers["txId"], data["answer"] = ident, "approve"
  if verification is not None: data.update(step_up_code=verification, step_up_code_autofilled="false")
  data = dict(sorted(data.items()))
  canonical = "\n".join((date, method, host.lower(), path, urlencode(data))).encode("ascii")
  signature = base64.b64encode(pkcs1_15.new(private).sign(SHA512.new(canonical))).decode("ascii")
  return duo_json(method, f"https://{host}{path}", verified=verification is not None, http=http, auth=(pkey, signature),
                  headers=headers, **{"params" if ident is None else "data": data})

def pending_pushes(key, http=None):
  reply = signed_push(key, http=http)
  response = reply.get("response")
  transactions = response.get("transactions") if isinstance(response, dict) else False
  require(reply.get("stat") == "OK" and (transactions is None or isinstance(transactions, list)),
          "Duo did not return a valid push poll.", DuoError)
  return {ident: item for item in transactions or [] if isinstance(item, dict)
          and isinstance(ident := item.get("urgid"), str) and re.fullmatch(r"[A-Za-z0-9_-]{1,128}", ident)}

class PushListener:
  def __init__(self, keys):
    self.keys, self.stop, self.status = keys, Event(), ""
    # Workers only assign whole values to latest and updates, so single dict operations need no lock.
    self.latest, self.updates, self.handled, self.errors = {}, {}, {name: set() for name in keys}, {}

  def __enter__(self):
    for item in self.keys.items(): Thread(target=self._poll, args=item, daemon=True).start()

  def __exit__(self, *_): self.stop.set()

  def _poll(self, name, key):
    with requests.Session() as http:  # each poller keeps its connection open instead of reconnecting every 5 seconds
      while not self.stop.is_set():
        try: update = pending_pushes(key, http)
        except Exception as error: update = str(error) if isinstance(error, DuoError) else "Invalid Duo push data."
        self.latest[name] = self.updates[name] = update
        self.stop.wait(5)

  def get(self):
    for name in self.keys:
      if (update := self.updates.pop(name, None)) is not None: return name, update

  def active(self, name, ident, transaction):
    latest, expiry = self.latest.get(name), transaction.get("expiration")
    return (isinstance(latest, dict) and latest.get(ident) == transaction
            and not (type(expiry) in (int, float) and time.time() >= expiry))

  def handle(self, name, transactions, ask):
    """Offer each new push for approval. Return False if the user stops."""
    if isinstance(transactions, str):
      if self.errors.get(name) != transactions: self.status = f"[{name}] {transactions} Retrying."
      self.errors[name] = transactions
      return True
    if self.errors.pop(name, None): self.status = f"[{name}] Mobile push connection restored."
    seen = self.handled[name]
    seen.intersection_update(transactions)
    for ident, transaction in transactions.items():
      if ident in seen or not self.active(name, ident, transaction): continue
      info = transaction.get("step_up_code_info")
      digits = info.get("num_digits") if isinstance(info, dict) else None
      if info is not None and (type(digits) is not int or not 3 <= digits <= 7):
        self.status = f"[{name}] Invalid Verified Duo Push metadata."
        seen.add(ident)
        continue
      label = f"[{name}] {'Verified Duo Push' if digits else 'Duo Mobile Push'}"
      summary = transaction.get("summary") or transaction.get("type") or "Sign-in"
      self.status = f"{label}: {printable(summary)}".strip()
      prompt, stop, valid, hint = (
        f"Enter the {digits}-digit verification code (blank to stop): ", "", rf"[0-9]{{{digits}}}", f"Enter exactly {digits} ASCII digits."
      ) if digits else ("[Enter/y] Approve, [s] skip, [q] stop: ", "q", "y?", "Press Enter to approve, or enter y, s, or q.")
      while self.active(name, ident, transaction):
        answer = ask(f"[{name}] {prompt}")
        if answer is None or (answer := answer.lower()) == stop: return False
        if not digits and answer in ("s", "n"):
          self.status = f"{label} skipped."
          break
        if not re.fullmatch(valid, answer):
          self.status = hint
          continue
        if not self.active(name, ident, transaction): continue
        try: reply = signed_push(self.keys[name], ident, answer if digits else None)
        except DuoError as error:
          self.status = f"{label} approval could not be confirmed. {error}"
          return True
        if digits and str(reply.get("code")) == "40032" and reply.get("stat") != "OK":
          self.status = "Incorrect verification code."
          continue
        self.status = f"{label} {'approved' if reply.get('stat') == 'OK' else 'rejected'}."
        break
      else:
        self.status = f"{label} is no longer pending."
        return True
      seen.add(ident)
    return True

# Terminal

def discard_queued(source):
  while not source.closed and (pending := get_typeahead(source) + source.read_keys() + source.flush_keys()):
    if {press.key for press in pending} & {Keys.Escape, Keys.ControlC, Keys.ControlD, Keys.ControlZ}: raise EOFError
  if source.closed: raise EOFError

def ask(session, prompt, *, secret=False, consent=False):
  source = session.app.input
  discard = partial(discard_queued, source) if consent else None
  with suppress(EOFError, KeyboardInterrupt), source.raw_mode():
    value = session.prompt(prompt, is_password=secret, pre_run=discard)
    if discard: discard()
    return value if secret else value.strip()

def chooser(session, title, rows, back="Back"):
  choices = [Choice(label, value=value) for label, value in (*rows, (back, 0))]
  app = select(title, choices=choices, input=session.app.input, output=session.app.output,
               use_shortcuts=len(choices) <= 36, use_jk_keys=False, erase_when_done=True,
               refresh_interval=.25, instruction=f"(Arrows, Enter, Esc/Backspace: {back})").application
  for key in (Keys.Escape, Keys.Backspace): app.key_bindings.add(key, eager=True)(lambda event: event.app.exit(result=0))
  return app

def choose(*args): return chooser(*args).run()

def confirm(session, title): return choose(session, title, [("No", 0), ("Yes", 1)])

def retry(session, message, action, *args):
  """Return the action's result, or None if it keeps failing and the user gives up."""
  while True:
    try: return action(*args)
    except ERRORS as error: print(f"{message} {error}")
    if not confirm(session, "Retry?"): return None

def new_password(session):
  while value := ask(session, "New vault password: ", secret=True):
    if len(value) < 12: print("Use at least 12 characters.")
    elif (again := ask(session, "Confirm password: ", secret=True)) in (value, None): return again
    else: print("Passwords do not match.")

def unlock(session, path):
  """Choose or create a vault. Return its path, password and rows, or None if the user backs out."""
  if path is None:
    default, new = DEFAULT_VAULT, object()
    vaults = sorted(path for path in default.parent.glob("*.kdbx") if path.is_file())
    if len(vaults) > 1:
      action = default.name if default in vaults else f"Create {default.name}"
      path = choose(session, "Choose a vault", [(action, default), *((p.name, p) for p in vaults if p != default), ("Create vault", new)])
    else: path = vaults[0] if vaults else default
    if path is new:
      if not (name := ask(session, "New vault filename: ")): return None
      require(name == Path(name).name and name not in (".", ".."), "Use a filename without a directory.")
      path = default.parent / (name if name.lower().endswith(".kdbx") else f"{name}.kdbx")
  if not path: return None
  path = path.resolve()
  if not path.exists():
    if not confirm(session, f"Create {path.name}?") or not (value := new_password(session)): return None
    write_vault(path, create_database(BytesIO(), password=value))
    return path, value, {}
  cached = vault_credential(path, "get_password")
  while (value := cached if cached is not None else ask(session, "Vault password: ", secret=True)) is not None:
    try:
      with open_vault(path, value) as (_, entries, _): return path, value, views(entries)
    except CredentialsError:
      print("The cached password was rejected." if cached is not None else "Incorrect vault password.")
      cached = None

def dashboard(vault, session, rows):
  """Show passcodes and handle pushes. Return True to open the keys menu."""
  def passcodes(rows, entries=None):
    """Return each visible entry's passcode. Given the open vault's entries, also issue HOTP codes and return whether to save."""
    codes, issued = {}, False
    for name, row in rows.items():
      if row.hidden or row.record is None: continue
      try:
        codes[name] = otp = otp_for(row.record)
        if isinstance(otp, pyotp.TOTP): continue
        codes[name] = "Refresh to generate a HOTP code."
        if entries: codes[name], issued = f"{issue_code(entries[name])[0]} (HOTP)", True
      except ERRORS: codes[name] = "Passcode unavailable."
    return codes, issued

  def refresh():
    """Read the vault once, and save every advanced HOTP counter together before any code is shown."""
    with open_vault(*vault) as (_, entries, save):
      codes, issued = passcodes(views(entries), entries)
      if issued: save()
    return codes

  def passcode(value):
    if isinstance(value, str): return value
    with suppress(*ERRORS):
      code, expiry = totp_code(value)
      return f"{code} (TOTP until {datetime.fromtimestamp(expiry):%H:%M:%S})"
    return "Passcode unavailable."

  def render(prompt=""):
    lines = (f"Vault: {vault[0].name}", *(f"- [{name}] {passcode(value)}" for name, value in codes.items()),
             f"Listening for Duo Push ({len(listener.keys)} keys)", listener.status,
             *(f"[{name}] {error}" for name, error in listener.errors.items()))
    return "\n".join(filter(None, lines)) + "\n" + prompt

  def poll(app):
    if not app.is_done and (update := listener.get()): app.exit(result=update)

  codes, listener = passcodes(rows)[0], PushListener(push_keys(rows))
  app = chooser(session, "Passcode screen", [("Refresh passcodes", "refresh"), ("Keys", "keys")], "Exit")
  app.layout.container = HSplit([Window(FormattedTextControl(render), dont_extend_height=True), app.layout.container])
  app.before_render += poll
  with listener:
    while event := app.run():
      if event == "keys": return True
      if event == "refresh":
        try: codes, listener.status = refresh(), ""
        except ERRORS as error: listener.status = f"Could not refresh. {error}"
      elif not listener.handle(*event, lambda prompt: ask(session, lambda: render(prompt), consent=True)): break

def add_key(vault, session, rows):
  if not (name := ask(session, "Nickname: ")): return
  check_title(rows, name)
  if not (uri := ask(session, "Duo activation URL or otpauth TOTP URI: ", secret=True)): return
  uri = uri.strip()
  target = None if uri.lower().startswith("otpauth:") else activation_target(uri)
  if (organization := ask(session, "Organization (optional): ")) is None: return
  if target is None: return add_entry(vault, name, {"totp_uri": uri}, organization)
  # Activation links work once, so catch anything that would block the save before using one.
  add_entry(vault, name, {}, organization)
  if record := retry(session, "Duo enrollment failed.", activate, *target):
    retry(session, "Duo enrollment succeeded. The local save failed.", add_entry, vault, name, record, organization)

def edit_key(vault, session, name, row):
  action = choose(session, row.label, [("Export OTP secret", "export")] * (row.record is not None) + [("Delete key", "delete")])
  if action == "export":
    print(row.record.get("totp_uri") or otp_for(row.record).provisioning_uri(
      name=name.replace(":", " -"), issuer_name=row.organization or "Duo"))
  elif action == "delete" and confirm(session, f"Delete {name}?"):
    with open_vault(*vault) as (database, entries, save):
      database.delete_entry(named_entry(entries, name))
      save()

def edit_in_keepassxc(vault, session):
  if launch(str(vault[0])): print(f"Could not open it. Open {vault[0]} in KeePassXC yourself.")
  ask(session, "Save and close the vault in KeePassXC, then press Enter: ")

def keys_menu(vault, session):
  """Show the keys menu until the user goes back. Return the rows it last read."""
  while True:
    with open_vault(*vault) as (_, entries, _): rows = views(entries)
    choices = [("Add key", partial(add_key, rows=rows)), ("Edit in KeePassXC", edit_in_keepassxc),
               *((row.label, partial(edit_key, name=name, row=row)) for name, row in rows.items())]
    if not (action := choose(session, "Keys", choices, "Passcode screen")): return rows
    try: action(vault, session)
    except ERRORS as error: print(error)

@contextmanager
def terminal_prompt():
  """Yield a prompt session in which Escape cancels."""
  bindings = KeyBindings()
  bindings.add(Keys.Escape, eager=True)(lambda event: event.app.exit(exception=EOFError))
  with closing(terminal_input.create_input()) as source:
    yield PromptSession(input=source, output=output.create_output(), history=history.DummyHistory(),
                        key_bindings=bindings, erase_when_done=True, refresh_interval=.25)

def run_dashboard(path):
  import_dashboard()
  require(sys.stdin.isatty() and sys.stdout.isatty() and (sys.platform == "win32" or not is_dumb_terminal()),
          "The dashboard needs an interactive terminal.")
  with suppress(EOFError, KeyboardInterrupt), terminal_prompt() as session:
    if unlocked := unlock(session, path):
      *vault, rows = unlocked
      while dashboard(vault, session, rows): rows = keys_menu(vault, session)

# Command line

def vault_command(args):
  path = (args.vault or DEFAULT_VAULT).resolve()
  if args.forget:
    vault_credential(path, "delete_password")
    return "Remembered unlock removed."
  require(path.is_file(), f"No vault found at {path}. Run this script without an action to create one.")
  if not args.remember and (password := vault_credential(path, "get_password")) is not None:
    with suppress(CredentialsError): return unlocked_command(args, path, password)
  with catch_warnings():
    simplefilter("error", getpass.GetPassWarning)
    password = getpass.getpass("Vault password: ")
  return unlocked_command(args, path, password)

def unlocked_command(args, path, password):
  with open_vault(path, password) as (_, entries, save):
    if args.remember:
      vault_credential(path, "set_password", password)
      require(vault_credential(path, "get_password") == password, "Saved unlock was not verified.", OSError)
      return "Vault unlock remembered."
    lines = []
    if args.p is not None:
      require(saved := named_entry(entries, args.p).password, "No password saved for that entry.")
      lines.append(saved)
    if args.k is not None:
      code, changed = issue_code(named_entry(entries, args.k))
      if changed: save()
      lines.append(code)
    return "\n".join(lines)

def main(argv=None):
  parser = argparse.ArgumentParser(description="Use a KDBX vault with Duo and standard TOTP. Without an action, open the live dashboard.")
  parser.add_argument("--vault", type=Path, help="KDBX vault path")
  parser.add_argument("-p", metavar="NAME", help="print the entry's saved password")
  parser.add_argument("-k", metavar="NAME", help="print the entry's OTP, on the line after the password if both are requested")
  group = parser.add_mutually_exclusive_group()
  group.add_argument("--remember", action="store_true", help="save unlock in Windows Credential Manager")
  group.add_argument("--forget", action="store_true", help="remove the saved unlock")
  args = parser.parse_args(argv)
  printing, managing = args.k is not None or args.p is not None, args.remember or args.forget
  if printing and managing: parser.error("-p and -k cannot be combined with --remember or --forget")
  try:
    if not (printing or managing): run_dashboard(args.vault)
    else: print(vault_command(args))
    return 0
  except (EOFError, KeyboardInterrupt): return 1
  except ERRORS as error:
    print(error, file=sys.stderr)
    return 1

if __name__ == "__main__": raise SystemExit(main())
