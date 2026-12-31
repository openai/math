module

public import OAI.MathematicalPhysics.VacuumCollapse.SmoothBranching.PayGrade.ReflectWallRecordFees

/-!
# A tactic for finite derivative order arithmetic

For comparing explicit budgets and paying the losses at regularity steps.
See `paygrade` below. Uses `omega`; for frequently reused bounds prefer
letting the tactic derive them once (as lemmas).
-/

namespace OAI.MathematicalPhysics.VacuumCollapse.SmoothBranching.PayGrade

set_option autoImplicit false

open scoped ContDiff
@[expose] public section

namespace Full
variable (a b : ℕ∞) (x : ℕ∞ω)
@[stripGrade] lemma cast (n : ℕ) : (n : ℕ∞ω) = ((n : ℕ∞) : ℕ∞ω) := rfl
@[stripGrade] lemma zero : (0 : ℕ∞ω) = ((0 : ℕ∞) : ℕ∞ω) := rfl
@[stripGrade] lemma one : (1 : ℕ∞ω) = ((1 : ℕ∞) : ℕ∞ω) := rfl
@[stripGrade] lemma ofNat (n : ℕ) [n.AtLeastTwo] :
    (OfNat.ofNat n : ℕ∞ω) = ((OfNat.ofNat n : ℕ∞) : ℕ∞ω) := rfl
@[stripGrade] lemma add : (↑a : ℕ∞ω) + ↑b = ↑(a + b) := rfl
@[stripGrade] lemma add_top : x + ⊤ = ⊤ := WithTop.add_top x
@[stripGrade] lemma top_add : ⊤ + x = ⊤ := WithTop.top_add x
@[stripGrade] lemma lt : (↑a : ℕ∞ω) < ↑b ↔ a < b := WithTop.coe_lt_coe
@[stripGrade] lemma le : (↑a : ℕ∞ω) ≤ ↑b ↔ a ≤ b := WithTop.coe_le_coe
@[stripGrade] lemma eq : (↑a : ℕ∞ω) = ↑b ↔ a = b := WithTop.coe_inj
@[stripGrade] lemma lt_top : (↑a : ℕ∞ω) < ⊤ := WithTop.coe_lt_top _
@[stripGrade] lemma le_top : x ≤ ⊤ := _root_.le_top
@[stripGrade] lemma top_lt : ¬ ⊤ < x := (le_top x).not_gt
@[stripGrade] lemma top_le : ¬ ⊤ ≤ (↑a : ℕ∞ω) := (lt_top a).not_ge
@[stripGrade] lemma eq_top : (↑a : ℕ∞ω) ≠ ⊤ := (lt_top a).ne
@[stripGrade] lemma top_eq : ⊤ ≠ (↑a : ℕ∞ω) := (lt_top a).ne'
end Full

namespace Lower
variable (a b : ℕ) (x : ℕ∞)
@[stripGrade] lemma zero : (0 : ℕ∞) = ((0 : ℕ) : ℕ∞) := rfl
@[stripGrade] lemma one : (1 : ℕ∞) = ((1 : ℕ) : ℕ∞) := rfl
@[stripGrade] lemma ofNat (n : ℕ) [n.AtLeastTwo] :
    (OfNat.ofNat n : ℕ∞) = ((OfNat.ofNat n : ℕ) : ℕ∞) := rfl
@[stripGrade] lemma add : (↑a : ℕ∞) + ↑b = ↑(a + b) := rfl
@[stripGrade] lemma add_top : x + ⊤ = ⊤ := WithTop.add_top (α := ℕ) x
@[stripGrade] lemma top_add : ⊤ + x = ⊤ := WithTop.top_add (α := ℕ) x
@[stripGrade] lemma lt : (↑a : ℕ∞) < ↑b ↔ a < b := ENat.natCast_lt_natCast
@[stripGrade] lemma le : (↑a : ℕ∞) ≤ ↑b ↔ a ≤ b := ENat.natCast_le_natCast
@[stripGrade] lemma eq : (↑a : ℕ∞) = ↑b ↔ a = b := ENat.natCast_inj
@[stripGrade] lemma lt_top : (↑a : ℕ∞) < ⊤ := ENat.natCast_lt_top _
@[stripGrade] lemma le_top : x ≤ ⊤ := _root_.le_top
@[stripGrade] lemma top_lt : ¬ ⊤ < x := (le_top x).not_gt
@[stripGrade] lemma top_le : ¬ ⊤ ≤ (↑a : ℕ∞) := (lt_top a).not_ge
@[stripGrade] lemma eq_top : (↑a : ℕ∞) ≠ ⊤ := (lt_top a).ne
@[stripGrade] lemma top_eq : ⊤ ≠ (↑a : ℕ∞) := (lt_top a).ne'
end Lower

attribute [stripGrade] ne_eq ge_iff_le gt_iff_lt ite_true ite_false
attribute [stripGrade] not_true_eq_false not_false_eq_true eq_self Bool.eq_false_iff

end
public meta section

open Lean Meta Elab Tactic

/-- Split remaining mode branches after unfolding the budget shorthand.
At a leaf only ordinary natural constraints remain. -/
private def finish (rules : SimpTheoremsArray) (g : MVarId)
    (extra : SimpTheorems := {}) (fuel := 4) : MetaM Unit := g.withContext do
  let ctx ← Simp.mkContext (config := { failIfUnchanged := false, proj := false })
    (simpTheorems := rules.push extra)
  let (some g, _) ← simpTarget g ctx | return
  let type ← g.getType
  if let fuel+1 := fuel then
    if let some e := type.find? (·.isAppOfArity ``ite 5) then
      let c := e.getAppArgs[1]!
      unless c.hasLooseBVars do
        let (yes, no) ← g.byCases c
        let t ← yes.mvarId.withContext do
          extra.add (.fvar yes.fvarId) #[] (← mkEqTrue (mkFVar yes.fvarId))
        finish rules yes.mvarId t fuel
        let f ← no.mvarId.withContext do
          extra.add (.fvar no.fvarId) #[] (← mkEqFalse (mkFVar no.fvarId))
        finish rules no.mvarId f fuel
        return
  let (facts, g) ← g.intros
  g.withContext do
    unless (← g.getType).isConstOf ``False do
      throwError "paygrade: unexpected simplification"
    for i in facts do
      if (← i.getType).isConstOf ``False then
        g.assign (mkFVar i)
        return
    Omega.omega (facts.toList.map mkFVar) g

/-- Mixed `ℕ` / `ℕ∞` / `ℕ∞ω` arithmetic with budgets.

Compare finite natural numbers (`omega`), also seen as orders. Order expressions
using `+`, constants and infinities are understood, but not free order variables
(orders must reduce to infinities or casts from naturals). Use `[fees]` on
budget definitions to have the tactic unfold them. A couple of simple
`if then else` choices (smooth-vs-finite budget) are OK.

Accepts hints; doesn't use the rest of the local context as omega facts. E.g.

```lean
example (n k : ℕ) (h : k ≤ n) : (k : ℕ∞ω) + 1 ≤ n + 2 := by paygrade [h]
```
-/
scoped syntax "paygrade" (" [" term,* "]")? : tactic

elab_rules : tactic
| `(tactic| paygrade $[[$facts,*]]?) => do
  let facts ← withMainContext do
    (facts.map (·.getElems) |>.getD #[]).mapM (fun stx => elabTerm stx none)
  liftMetaFinishingTactic fun g => g.withContext do
    let goal ← instantiateMVars (← g.getType)
    let hs ← instantiateMVars (← mkArrowN ((← facts.mapM inferType).push (mkNot goal))
      (mkConst ``False))
    if hs.hasExprMVar then throwError "paygrade: incomplete problem {hs}"
    unless ← isProp goal do throwError "paygrade expects a proposition"
    let hole ← mkFreshExprMVar hs
    finish #[← feeRules.getTheorems, ← elimination.getTheorems] hole.mvarId!
    let lem ← mkAuxTheorem hs (← instantiateMVars hole)
    let pf := mkApp2 (mkConst ``Classical.byContradiction) goal (mkAppN lem facts)
    g.assign pf

end

end OAI.MathematicalPhysics.VacuumCollapse.SmoothBranching.PayGrade
