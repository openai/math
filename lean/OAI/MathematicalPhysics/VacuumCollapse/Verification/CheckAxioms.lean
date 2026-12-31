module

public import Lean.Environment
import Lean.Util.FoldConsts

/-!
# Inspect the axioms of a full import

The traversal starts at every constant from a collapse module in the import,
including private declarations. For inductive types it follows the entire
mutual block and its constructors. For repeated names it takes the union
of their dependencies.

As with `#print axioms`, this inspects syntactic dependencies in the compiled
environment and trusts Lean and its compiler. See the Con Leche instructions
for independent proof verification.

Importing or compiling this module performs no checks.
-/

namespace OAI.MathematicalPhysics.VacuumCollapse.Verification.CheckAxioms

set_option autoImplicit false

open Lean

private def isProjectModule (n : Name) : Bool :=
  (`OAI.MathematicalPhysics.VacuumCollapse).isPrefixOf n

private def allowed : List Name := [`propext, `Classical.choice, `Quot.sound]

private def dependencies (ci : ConstantInfo) : Array Name :=
  ci.type.getUsedConstants ++
  match ci with
  | .axiomInfo _ => #[]
  | .defnInfo d => d.value.getUsedConstants
  | .thmInfo d => d.value.getUsedConstants
  | .opaqueInfo d => d.value.getUsedConstants
  | .inductInfo d => (d.all ++ d.ctors).toArray
  | .ctorInfo d => #[d.induct]
  | .recInfo d => d.rules.foldl (init := d.all.toArray)
      fun deps r => deps ++ r.rhs.getUsedConstants
  | .quotInfo _ => #[`Eq]

/-- Inspect a previously loaded environment. -/
public def loaded (env : Environment) : IO Unit := do
  let mut constants : Std.HashMap Name (List ConstantInfo) := {}
  let mut todo := #[]
  let mut nModules := 0
  for m in env.header.modules, data in env.header.moduleData do
    let ours := isProjectModule m.module
    if ours then
      nModules := nModules + 1
    for ci in data.constants do
      constants := constants.alter ci.name fun xs => some (ci :: xs.getD [])
      if ours then
        todo := todo.push ci.name
  IO.println s!"Project: {nModules} modules, {todo.size} constants (counting duplicates)"
  if todo.isEmpty then
    throw (IO.userError "Empty project?")

  let mut seen : Std.HashSet Name := {}
  while let some name := todo.back? do
    todo := todo.pop
    if seen.contains name then
      continue
    seen := seen.insert name
    let some cis := constants[name]? | throw (IO.userError s!"Unknown constant: {name}")
    for ci in cis do
      if let .axiomInfo _ := ci then
        if !allowed.contains ci.name then
          throw (IO.userError s!"Extra axiom: {ci.name}")
      for dep in dependencies ci do
        todo := todo.push dep

  -- Sanity: we expect all three to occur.
  for name in allowed do
    if !seen.contains name then
      throw (IO.userError s!"Unexpectedly didn't reach: {name}")
  IO.println s!"Reached {seen.size} names. No extra axioms found (allowed: {allowed})."

/-- Check every project declaration in the given imports, including their
private parts. Call with a nonempty array of collapse module names. -/
public def modules (roots : Array Name) : IO Unit := do
  if roots.isEmpty then throw <| IO.userError "no modules were given"
  for root in roots do
    unless isProjectModule root do throw <| IO.userError s!"expected a collapse module, got {root}"
  IO.println s!"Inspecting imports of {roots.toList}"
  initSearchPath (← findSysroot)
  let env ← importModules (roots.map fun n => { module := n }) {}
    (level := .private) (loadExts := false)
  loaded env

end OAI.MathematicalPhysics.VacuumCollapse.Verification.CheckAxioms
