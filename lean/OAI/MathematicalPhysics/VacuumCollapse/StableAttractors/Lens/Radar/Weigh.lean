module

public import OAI.MathematicalPhysics.VacuumCollapse.StableAttractors.Lens.Radar.Basic
public import OAI.MathematicalPhysics.VacuumCollapse.StableAttractors.CalcDominance

/-!
# Scale arithmetic in the focusing argument

Thin wrapper `weigh` for `dominance only`; throughout the inversion
argument we use a few standard scales bundled in structures, and
want the solver to know the component bounds. Also a local extension
for `est` side conditions, enabled via `open scoped Weigh`.
Import privately.
-/

namespace OAI.MathematicalPhysics.VacuumCollapse.StableAttractors.Lens.Radar.Weigh

set_option autoImplicit false

meta section

open Lean Meta Elab Tactic

/-- Unfold key abbreviations in the input to dominance. -/
def expand (e : Expr) (bang : Bool) : MetaM Expr := do
  let e ← if bang then zetaReduce e else pure e
  deltaExpand e fun n => n == ``a || n == ``err

abbrev M := StateRefT (Array Expr) MetaM

partial def addEv (pf : Expr) (body : Expr) : M Unit := withIncRecDepth do
  let b := (mkApp body (.bvar 0)).headBeta.consumeMData
  if b.isAppOfArity ``And 2 then
    let x := mkLambda `i .instImplicit (mkConst ``Cur) b.appFn!.appArg!
    let y := mkLambda `i .instImplicit (mkConst ``Cur) b.appArg!
    let pair ← mkAppM ``Iff.mp #[mkApp2 (mkConst ``Ev.and_iff) x y, pf]
    addEv (.proj ``And 0 pair) x
    addEv (.proj ``And 1 pair) y
  else
    modify (·.push pf)

/-- Expand the bundles used to present scale inequalities. -/
partial def add (pf : Expr) : M Unit := withIncRecDepth do
  let ty ← instantiateMVars (← inferType pf)
  let t := ty.headBeta.consumeMData
  if t.isAppOf ``Saving || t.isAppOf ``Bands then
    let n := t.getAppFn.constName!
    for i in [:(getStructureFields (← getEnv) n).size] do add (.proj n i pf)
  else if t.isAppOfArity ``Ev 1 then addEv pf t.appArg!
  else modify (·.push pf)

def weighCore (g : MVarId) (hs : Array Expr) (bang : Bool) : MetaM Unit := do
  let t ← expand (← instantiateMVars (← g.getType)) bang
  let (_, extra) ← (hs.forM add).run #[]
  let extra ← extra.mapM fun pf => do
    let ty ← instantiateMVars (← inferType pf)
    unless ← isProp ty do throwError "weigh: expected proof"
    let ty' ← expand ty bang
    -- Preserve the proof with an expanded statement.
    return if ty' == ty then pf else mkApp2 (mkConst ``id [.zero]) ty' pf
  let pf ← Dominance.prove t extra { only := true, fuel := 4000, defeq := bang }
  if ← g.isAssignedOrDelayedAssigned then throwError "weigh: goal already assigned"
  unless ← g.checkedAssign pf do throwError "weigh: assignment failed"

public section
open scoped Est

syntax weighTk := (&"weigh" <|> &"weigh!")

/-- Asymptotic dominance calculation. Like `dominance only` (expects
canonical instances) but unfolds `a` and `err`, and reads `Saving`,
`Bands` and conjunctions under `Ev` as extra hypotheses.
`weigh!` unfolds local lets and tries harder to unify. -/
scoped syntax weighTk (" [" term,* "]")? : tactic

elab_rules : tactic
  | `(tactic| $tk:weighTk $[[$hs,*]]?) => withMainContext do
    let g ← getMainGoal
    let bang := tk matches `(weighTk| weigh!)
    let mut extra := #[]
    if let some args := hs then
      for h in args.getElems do extra := extra.push (← elabTerm h none)
    unless g == (← getMainGoal) do throwError "weigh: goal changed"
    weighCore g extra bang
    replaceMainGoal []

-- Fast trivial side discharge for symbol order and cost goals.

scoped elab &"est_banner" : tactic => liftMetaTactic fun g => g.withContext do
  let t ← instantiateMVars (← g.getType)
  if t.hasExprMVar then failure
  if t.isAppOfArity ``LE.le 4 && (t.getArg! 0).isAppOf ``Mask then
    return ← g.apply (← mkConstWithFreshMVarLevels ``le_rfl)
  if t.isForall && t.bindingBody!.isAppOf ``Gauge.Dom then
    let (_, g') ← g.intro1
    return ← withImplicit <|
      g'.apply (← mkConstWithFreshMVarLevels ``Gauge.Dom.refl)
  failure

scoped macro_rules | `(tactic| est_side) => `(tactic| est_banner)

end
end

end OAI.MathematicalPhysics.VacuumCollapse.StableAttractors.Lens.Radar.Weigh
