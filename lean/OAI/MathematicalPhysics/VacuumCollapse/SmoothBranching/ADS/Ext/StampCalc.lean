module

public import OAI.MathematicalPhysics.VacuumCollapse.SmoothBranching.ADS.Ext.Stamp
public meta import OAI.MathematicalPhysics.VacuumCollapse.SmoothBranching.ADS.Ext.Stamp

/-!
# Price arithmetic with a list of inequalities to add

Augment `stamp_price` for the case that you know an explicit way for
the goal to be an arithmetic consequence of inequalities. Proves
the result if the goal minus the listed inequalities can be compared
using the homogeneous-weight tactic (i.e. just the explicit slot
prices, and the weight, after cancellation of offsets).

Use `stamp_calc hw [h₁, h₂, ...]`, where each hint is a fully
specified proof term (as in `rlinear`); goals and hints are `≤` or
`<` on the reals. Provide `hw` for the weight **as a single term**.
The hints are only used as instructed, e.g. to use a hint twice,
write it twice. Remainder comparison can be weak if at least
one hint is strict. No hints is equivalent to using
`stamp_price hw` directly.
-/

namespace OAI.MathematicalPhysics.VacuumCollapse.SmoothBranching.ADS.Ext.StampCalc

set_option autoImplicit false

public section
open scoped Stamp

variable {x y a b : ℝ}

theorem le_le (h : a ≤ b) (k : x-a ≤ y-b) : x ≤ y :=
  (sub_add_cancel x a).symm.le.trans
    ((add_le_add k h).trans_eq (sub_add_cancel y b))

theorem le_lt (h : a ≤ b) (k : x-a < y-b) : x < y :=
  (sub_add_cancel x a).symm.trans_lt
    ((add_lt_add_of_lt_of_le k h).trans_eq (sub_add_cancel y b))

theorem lt_lt (h : a < b) (k : x-a ≤ y-b) : x < y :=
  (sub_add_cancel x a).symm.trans_lt
    ((add_lt_add_of_le_of_lt k h).trans_eq (sub_add_cancel y b))

theorem lt_le (h : a < b) (k : x-a ≤ y-b) : x ≤ y :=
  le_le h.le k

open Lean Meta Elab Tactic

meta def strict (e : Expr) : MetaM Bool := do
  let e ← instantiateMVars e
  if e.isAppOf ``LE.le then return false
  if e.isAppOf ``LT.lt then return true
  throwError "expected a ≤ or < inequality, got {e}"

scoped elab &"stamp_calc" w:term:max "[" hs:term,* "]" : tactic => withMainContext do
  for h in hs.getElems do
    let p ← elabTerm h none
    let nm ← match ← strict (← inferType p), ← strict (← getMainTarget) with
      | true, true => pure ``lt_lt
      | true, false => pure ``lt_le
      | false, true => pure ``le_lt
      | false, false => pure ``le_le
    let tgt ← instantiateMVars (← getMainTarget)
    let #[_,_,x,y] := tgt.getAppArgs | throwError "expected binary inequality"
    let op ← mkAppOptM nm #[some x, some y, none, none, some p]
    liftMetaTactic fun g => g.apply op
  evalTactic (← `(tactic| stamp_price $w))

end

example {x y a b w : ℝ} (hw : 0 < w) (h : x ≤ y+w) (k : a-w < b) :
    x + a < y + b + 3*w := by
  stamp_calc hw [h,k]

end OAI.MathematicalPhysics.VacuumCollapse.SmoothBranching.ADS.Ext.StampCalc
