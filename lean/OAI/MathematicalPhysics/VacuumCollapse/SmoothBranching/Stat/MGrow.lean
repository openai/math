module

public import OAI.MathematicalPhysics.VacuumCollapse.SmoothBranching.Stat.FreqBasic

/-!
# Growth comparisons in statistical estimates

Thin wrapper `mgrow`: unfold optional additional definitions (on top of
those in `fgrow`); adds hints for minimum and maximum.
-/

namespace OAI.MathematicalPhysics.VacuumCollapse.SmoothBranching.Stat.MGrow

set_option autoImplicit false

@[expose] public section

open Ultra

theorem minHint (x y : ℝ) :
    min x y ≤ x ∧ min x y ≤ y ∧ (min x y = x ∨ min x y = y) :=
  ⟨min_le_left .., min_le_right .., (le_total x y).imp min_eq_left min_eq_right⟩

theorem maxHint (x y : ℝ) :
    x ≤ max x y ∧ y ≤ max x y ∧ (max x y = x ∨ max x y = y) :=
  ⟨le_max_left .., le_max_right .., (le_total y x).imp max_eq_left max_eq_right⟩

meta section
open Lean Meta Elab Tactic

def hook (x : Expr) : MetaM (Array Expr) := do
  match_expr x with
  | Min.min _ _ a b => return #[← mkAppM ``minHint #[a, b]]
  | Max.max _ _ a b => return #[← mkAppM ``maxHint #[a, b]]
  | _ => return #[]

def run (tac : Name) (extra : Array Name) (hs : Array Term) (ids : Array Ident) : TacticM Unit :=
  closeMainGoalUsing tac fun target _ => do
    let more ← ids.mapM fun id => realizeGlobalConstNoOverloadWithInfo id
    let ns := #[``Tiny, ``Tame] ++ extra ++ more
    let unfoldMore := fun e => do Core.betaReduce (← deltaExpand e ns.contains)
    let hyps ← hs.mapM fun stx => elabTerm stx none
    let hyps ← hyps.mapM fun h => do
      let h ← instantiateMVars h
      let t ← instantiateMVars (← inferType h)
      let t' ← unfoldMore t
      if t == t' then return h
      mkExpectedTypeHint h t'
    Grow.prove (← unfoldMore (← instantiateMVars target)) hyps hook

/-- Like `fgrow` (growth comparisons), with hints for min/max
(many may be expensive). Optionally `mgrow [hints] unfolding [defs]`
to delta-expand user definitions. -/
scoped syntax &"mgrow" "[" term,* "]" (&" unfolding " "[" ident,* "]")? : tactic

elab_rules : tactic
| `(tactic| mgrow [$hs,*] $[unfolding [$ids,*]]?) =>
  run `mgrow #[] hs.getElems (ids.map (·.getElems) |>.getD #[])

end

end

end OAI.MathematicalPhysics.VacuumCollapse.SmoothBranching.Stat.MGrow
