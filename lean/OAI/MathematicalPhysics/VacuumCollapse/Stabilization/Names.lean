module

public meta import Lean.Elab.Command

/-!
# Method notation in the stabilization paper

Paper IV specializes parts of `VacuumCollapse.SmoothBranching` in
`VacuumCollapse.Stabilization.Branching`. It often defines a method for a shared
object in the specialized namespace, or uses a shared method on a specialized object.

With the `Stabilization.Names` scope open, `open_stabilization_methods` lets
Lean find those methods through dot notation. The additional lookup paths last
for the current section. Lean checks the receiver's type at each use.
-/

namespace OAI.MathematicalPhysics.VacuumCollapse.Stabilization.Names
open Lean Elab Command

meta section

private def addMethod (opens : List OpenDecl) (name target : Name) : List OpenDecl :=
  let d := OpenDecl.explicit name target
  if opens.contains d then opens else d :: opens

/-- Enable method lookup across the shared and specialized namespaces.
Repeat this command after a new export to use its fields across namespaces. -/
scoped elab "open_stabilization_methods" : command => do
  let common := `OAI.MathematicalPhysics.VacuumCollapse.SmoothBranching
  let specialized := `OAI.MathematicalPhysics.VacuumCollapse.Stabilization.Branching
  let env ← getEnv
  let mut opens := (← getScope).openDecls
  for (source, target) in [(common, specialized), (specialized, common)] do
    opens := addMethod opens source (mkPrivateName env target)
    opens := addMethod opens source target
  -- For an exported method, give Lean the declaration the export points to.
  for (aliasName, targets) in (getAliasState env).toList do
    let route ←
      if common.isPrefixOf aliasName then
        pure (aliasName.replacePrefix common specialized)
      else if specialized.isPrefixOf aliasName then
        pure (aliasName.replacePrefix specialized common)
      else continue
    let receiver := route.getPrefix
    if env.contains receiver || env.contains (mkPrivateName env receiver) then
      for target in targets do
        if target != aliasName then
          opens := addMethod opens route target
  modifyScope fun s => { s with openDecls := opens }

end

end OAI.MathematicalPhysics.VacuumCollapse.Stabilization.Names
