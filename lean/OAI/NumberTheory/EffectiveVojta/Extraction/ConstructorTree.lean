module

public meta import Lean.Elab.Tactic.ElabTerm
public meta import Lean.Meta.Tactic.AuxLemma

/-!
# Expanding a closed expression into constructors and numerals

`explicit_value% e` expands a closed term using shared subexpressions.
`explicit_rfl` proves that the result equals the initial term by kernel
definitional equality. The methods follow Lean's expression reduction and
auxiliary lemma facilities.
-/

public meta section

namespace OAI.NumberTheory.EffectiveVojta.Extraction

open Lean Meta Elab Tactic

def requireClosed (e : Expr) : MetaM Unit := do
  if e.hasLooseBVars || e.hasFVar || e.hasMVar || e.hasLevelParam then
    throwError "expected closed expression at concrete universes"

/-- Check as a kernel proof by auxiliary lemma (e.g. for expensive reflexivity
steps). `proof` needn't have been checked by the elaborator. -/
def viaKernel (goal proof : Expr) : MetaM Expr := do
  requireClosed goal
  requireClosed proof
  withOptions (fun opts => Elab.async.set opts false) do
    return Lean.mkConst (← mkAuxLemma [] goal proof (cache := false))

/-- UniformSolver a closed equality goal by reflexivity, using kernel reduction.
Requires concrete universes, e.g. suitable at the very end of the proof. -/
elab "explicit_rfl" : tactic =>
  closeMainGoalUsing `explicit_rfl fun goal _ => do
    let goal ← instantiateMVars goal
    let some (_, lhs, _) := goal.eq? | throwError "expected equation"
    viaKernel goal (← mkEqRefl lhs)

private partial def constructorDAG (e : Expr) : MonadCacheT Expr Expr MetaM Expr :=
  checkCache e fun _ => withIncRecDepth do
    let v := (← whnf e).consumeMData
    if let some n := v.rawNatLit? then return mkRawNatLit n
    let .const name levels := v.getAppFn.consumeMData
      | throwError "not a constructor application:{indentExpr v}"
    if name == ``Nat.zero then return mkRawNatLit 0
    let .ctorInfo ci ← getConstInfo name
      | throwError "expected a constructor, got {name}"
    let args := v.getAppArgs
    if args.size != ci.numParams + ci.numFields then
      throwError "expected fully applied constructor {name}"
    let args ← args.mapM constructorDAG
    if name == ``Nat.succ then
      if let some n := args[0]!.rawNatLit? then return mkRawNatLit (n + 1)
    return mkAppN (Lean.mkConst name levels) args

/-- Construct a fully explicit constructor application DAG, by reducing
a closed expression. Constructor arguments (including implicits) must all
reduce to constructors or natural number literals. Thus intended for
specific inductives, e.g. raw untyped first-order syntax; not general
polymorphic containers.

This is *not* a proof that the result equals the original; users
can certify equality with `explicit_rfl`. -/
elab:max "explicit_value% " e:term:max : term <= type => do
  let v ← Term.withSynthesize <| Term.elabTermEnsuringType e type
  let v ← instantiateMVars v
  requireClosed v
  withTransparency .all (constructorDAG v).run

end OAI.NumberTheory.EffectiveVojta.Extraction
