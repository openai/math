module

public meta import Lean.Elab.Command
meta import Lean.Util.CollectAxioms

/-!
# Inspect the release theorems

Call `fromFile` from a Lean session that has imported the theorems.
Importing or compiling this module performs no checks.
-/

namespace OAI.MathematicalPhysics.VacuumCollapse.Verification.Check

open Lean Elab Command

/-- Print the type and axioms of each theorem. Fail if any name is missing,
is not a theorem or uses an axiom outside the three listed here. -/
public meta def results (targets : Array Name) : CommandElabM Unit := do
  if targets.isEmpty then throwError "No theorem names were given"
  let allowed : List Name := [`propext, `Classical.choice, `Quot.sound]
  let env ← getEnv
  let mut seen : NameSet := {}
  for n in targets do
    if seen.contains n then throwError "Repeated theorem {n}"
    seen := seen.insert n
    let some (.thmInfo t) := env.find? n | throwError "Missing proof of {n}"
    let used ← collectAxioms n
    if let some ax := used.find? (fun a => !allowed.contains a) then
      throwError "{n} uses the additional axiom {ax}"
    logInfo m!"{n} : {t.type}\nAxioms {used.toList}"
  logInfo m!"Inspected {targets.size} theorems"

/-- Read one fully qualified theorem name per line. Blank lines are ignored. -/
public meta def fromFile (file : System.FilePath) : CommandElabM Unit := do
  let lines := (← IO.FS.readFile file).splitOn "\n"
  let names := lines.map (fun s => s.trimAscii.toString) |>.filter (· != "")
  results (names.map String.toName).toArray

end OAI.MathematicalPhysics.VacuumCollapse.Verification.Check
