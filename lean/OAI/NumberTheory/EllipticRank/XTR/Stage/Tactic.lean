module
public import OAI.NumberTheory.EllipticRank.XTR.Stage.Rules

public meta section
namespace OAI.NumberTheory.RankCircuits
open NSA.Scale.R
open Lean Meta Elab Tactic HX.Obj
open OAI.NumberTheory.EllipticRank.XDerive

/-- Read a goal in an arbitrary two-flag frame. Expression syntax assembles
two-score evaluators. Optional list of hypotheses (e.g., box/inequality
on flags) evaluated as well. See Stage. -/
scoped syntax (name := stageTac) &"stage" ppSpace term:max ppSpace term:max (ppSpace "[" term,* "]")? : tactic
elab_rules : tactic
 | `(tactic| stage $X $Y $[[$hs,*]]?) => do
  withMainContext do
    let x ← elabTerm X none
    let y ← elabTermEnsuringType Y (← inferType x)
    let s ← mkAppM ``stageOf #[x,y]
    let mut pf ← solve (← mkAppM ``Stage.Goal #[s, ← getMainTarget])
    if let some hs := hs then
      for h in hs.getElems.reverse do
        let e ← elabTerm h none
        let hyp ← solve (← mkAppM ``Stage.Hyp #[s, ← inferType e])
        pf ← mkAppM ``Stage.usingHyp #[s,pf,hyp,e]
    let tm ← mkAppM ``Stage.finish #[s,pf]
    let dom ← inferType tm
    let goal ← mkFreshExprSyntheticOpaqueMVar dom.bindingDomain!
    (← getMainGoal).assign (mkApp tm goal)
    replaceMainGoal [goal.mvarId!]
  evalTactic (← `(tactic|
    try dsimp only [val_zero,val_one,val_ofNat,val_natCast,val_intCast,val_add,
      val_sub,val_neg,val_mul,val_pow,val_div,val_inv,val_max,val_min,val_abs]))

end OAI.NumberTheory.RankCircuits
