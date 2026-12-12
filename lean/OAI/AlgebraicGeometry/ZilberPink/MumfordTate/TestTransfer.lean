module

public import OAI.AlgebraicGeometry.ZilberPink.MumfordTate.Transverse
public import OAI.AlgebraicGeometry.ZilberPink.MumfordTate.ReturnContrast
public import OAI.AlgebraicGeometry.ZilberPink.MumfordTate.WeightEstimate

/-!
# DigitBand transfer
-/

@[expose] public section

noncomputable section

namespace OAI.AlgebraicGeometry.ZilberPink.MumfordTate

open Period Matrix OAI.NumberTheory.Transcendence Groups PeriodBounds MarkedSystems FormalFlags FlagInterpolation
open scoped Matrix.Norms.Elementwise

open Nonstandard Availability

open Grid

lemma ribbon : ∀ᵂ M, ∀ [BandRules M] [AutWorld M]
    {X : InternalSystem} {s : Head X} {e : ★TensorExpr} [Finite (X.track e).E]
    (R : ExpressionBounds X e) {i j : (X.track e).E} {z : ★ℂ} {v : IntegralColumns X e} {k},
    ☆(TransverseCoordinate X.X s e i j z v) → Subpower k ☆(‖v‖) →
    DigitBand k i j R.d R.w (comparison X e s) z (lone _ v) := by
  eventually M =>
  intro _ _ X s e _ R i j z v k h small
  have g := R.scope.good
  refine ⟨‡lone_small _ _ (small.of_le (by transfer; exact le_rfl)), ?_,?_,?_,?_,?_,?_,?_⟩
  · intro l pos
    have t : 0 < asVec ℤ (X.track e).E ✧(wt e X.X.weight) l := by
      rw [← R.marks.weight]; exact Int.cast_pos.mpr pos
    unfold lone
    lin_transfer [g,h,t]
    intro g h t
    apply (Int.cast_eq_zero (α:=ℂ)).mp
    exact mem_std.mp ((keeps_iff_std g).mp h.keeps).1 l (neg_lt_zero.mpr t)
  · apply (Int.cast_eq_zero (α:=★ℤ)).mp
    rw [show (R.d j : ★ℤ) = _ from congrFun R.marks.grade j]
    lin_transfer [h]; exact fun h => h.grade
  · apply (Int.cast_eq_zero (α:=★ℤ)).mp
    rw [show (R.w j : ★ℤ) = _ from congrFun R.marks.weight j]
    lin_transfer [h]; exact fun h => h.weight
  · intro l
    unfold comparison
    split
    · subst l
      lin_transfer [h]; intro h; erw [pan_P,h.eye,ite_eq_left rfl]
    next ne =>
      lin_transfer [h,ne]; intro h ne; erw [pan_P,h.eye,ite_eq_right ne]
  · unfold lone
    lin_transfer [h]; exact fun h => h.lead
  · intro l neg
    have t : asVec ℤ (X.track e).E ✧(wt e X.X.grade) l < 0 := by
      rw [← R.marks.grade];exact Int.cast_lt_zero.mpr neg
    unfold comparison sea lone zReal cxMap
    lin_transfer [g,h,t]
    intro g h t
    rw [pan_P]
    exact mem_std.mp ((keeps_iff_std g).mp h.keeps).2 l t
  · unfold comparison sea lone zReal cxMap
    lin_transfer [h]
    intro h; rw [pan_P]
    exact h.slot

end OAI.AlgebraicGeometry.ZilberPink.MumfordTate
