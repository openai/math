module
public import OAI.Analysis.AsymptoticField.SeparatedParameters.Definition
public import OAI.Analysis.AsymptoticField.Sequence


open OAI.Analysis.AsymptoticField.SeparatedParameters

namespace OAI.MathematicalPhysics.NavierStokes.Singularities.Assembly

public meta section
open Lean Elab
open Analysis.AsymptoticField

/-- Add requested types together with their dependencies. Reading each type's
telescope already gives the transitive dependencies, in topological order. -/
private def closeClasses (ids : Array Ident) : CoreM (Array Name) := do
  let mut result := #[``Params, ``Scale]
  for id in ids do
    let name ← realizeGlobalConstNoOverloadWithInfo id
    let mut ty := (← getConstInfo name).type
    while ty.isForall do
      let some dep := ty.bindingDomain!.getAppFn.constName?
        | throwErrorAt id "expected class parameter"
      unless result.contains dep do
        result := result.push dep
      ty := ty.bindingBody!
    unless result.contains name do
      result := result.push name
  return result

private def brackets {m : Type → Type} [Monad m] [MonadQuotation m] (xs : Array Name) :
    m (Array (TSyntax ``Parser.Term.bracketedBinder)) :=
  xs.mapM fun x => `(bracketedBinder| [$(mkCIdent x)])

/-- `wvariable X Y ...` adds section variables for `Params`, `Scale`, the
listed classes and their dependencies (skipping classes already present). -/
elab "wvariable" ids:(ppSpace colGt ident)* : command => do
  let names ← Command.runTermElabM fun fvars => do
    let old ← fvars.mapM fun x => return (← Meta.inferType x).getAppFn.constName?
    return (← closeClasses ids).filter fun x => !old.contains (some x)
  unless names.isEmpty do
    let bs ← brackets names
    Command.elabCommand (← `(variable $bs:bracketedBinder*))

/-- `WStep (X Y) (Z : Law)` denotes
`∀ᶠ p in separated, ∀ [Scale] ... [X] ... [Y], ∃ _ : Z, Law`.

The additional hypotheses are those needed for the types `X` and `Y`.
Both lists can be of arbitrary length (including zero). -/
elab:max "WStep " "(" ids:ident* ") " "(" news:ident* ":" tgt:ident ")" : term => do
  let bs ← brackets ((← closeClasses ids).extract 1)
  let mut rhs ← `($tgt:ident)
  for z in news.reverse do
    rhs ← `(∃ _ : $z:ident, $rhs)
  let stx ← `(Filter.Eventually (fun _ : Params => ∀ $bs:bracketedBinder*, $rhs) separated)
  Term.elabTerm stx none

end

end OAI.MathematicalPhysics.NavierStokes.Singularities.Assembly
