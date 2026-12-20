module
public meta import OAI.NumberTheory.BSD.RADCOM.Chase.Solver
public meta import Lean.Elab.Tactic.ElabTerm
public meta import Lean.Elab.ConfigEval

/-! Implementation of `chase`; not a user-facing import. -/

public meta section
namespace OAI.NumberTheory.BSD.RADCOM.Chase
open Lean Meta Elab Tactic

declare_config_elab elabConfig Config

def proveGoal (norm : NormBatch) (p : Expr) (cfg : Config) (only : Bool)
    (facts : Array Expr) : MetaM Expr := do
  withNewMCtxDepth <| withConfig (fun _ => { transparency := .instances }) do
    let p ← instantiateMVars p
    let mut premises := #[]
    for h in facts do
      let h ← instantiateMVars h
      premises := premises.push ⟨← instantiateMVars (← inferType h), h⟩
    unless only do
      for decl in ← getLCtx do
        if !decl.isImplementationDetail then
          premises := premises.push ⟨← instantiateMVars decl.type, decl.toExpr⟩
    let proof ← instantiateMVars (← Solver.run norm p premises cfg)
    if ← hasAssignableMVar proof then throwError "chase: internal unresolved metavariable"
    -- Final conversion; the kernel will check the full proof.
    unless ← withTransparency .all <| Triggers.same (← inferType proof) p do
      throwError "chase: result type mismatch"
    return proof

def close (norm : NormBatch) (cfg : Syntax) (only : Bool) (args : Array Term) : TacticM Unit := do
  let goal ← getMainGoal
  closeMainGoalUsing `chase fun p _ => do
    let start := (← getMCtx).mvarCounter
    let cfg ← elabConfig cfg
    let facts ← args.mapM fun arg => elabTerm arg none
    for f in facts do
      logUnassignedAndAbort (← filterOldMVars (← getMVars f) start)
    if ← goal.isAssignedOrDelayedAssigned then throwError "chase: goal already assigned"
    proveGoal norm p cfg only facts

end OAI.NumberTheory.BSD.RADCOM.Chase
