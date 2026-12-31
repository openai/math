module

public import OAI.NumberTheory.Langlands.ArithmeticIntersections.Box.BoxProfile
import Mathlib.MeasureTheory.Integral.Prod
import Mathlib.Analysis.SpecialFunctions.Integrals.Basic

/-! Values and moments of the rectangular profiles. -/

@[expose] public section

noncomputable section

namespace OAI.NumberTheory.Langlands.ArithmeticIntersections.Box

open MeasureTheory.Langlands

open _root_.MeasureTheory TimeGroup
open scoped Classical

variable {G : Type*} {L : ℝ} (B : Box L) {s : Set G}
  [TopologicalSpace G] [CompactSpace G] [MeasurableSpace G]

lemma bar_apply (hs : MeasurableSet s) (z : TimeGroup G) :
    B.bar hs z =
      if z.1.toAdd ∈ B.band.region ∧ z.2 ∈ s then B.age else 0 := by
  simp [bar, Profile.coe_bar, Set.indicator, max_eq_left B.pos.le, FBand.region]

lemma profile_apply (z : TimeGroup G) :
    B.profile z = if z.1.toAdd ∈ B.band.region then B.age else 0 := by
  simp [profile, bar_apply]

variable [Group G] [BorelSpace G] [IsTopologicalGroup G]

set_option backward.isDefEq.respectTransparency.types false in
lemma integral_mul_bar (f : ℝ → ℝ) (hs : MeasurableSet s) :
    ∫ z : TimeGroup G, f z.1.toAdd * B.bar hs z ∂kappa G =
      B.age * (∫ x in B.band.region, f x) * (haarProb G).real s := by
  let R := rect B.band.lo B.band.hi s
  have h : (fun z : TimeGroup G => f z.1.toAdd * B.bar hs z) =
      R.indicator (fun z => f z.1.toAdd * B.age) := by
    ext z
    simp only [bar_apply, R, Set.indicator, mem_rect, FBand.region]
    split_ifs <;> simp
  rw [h, integral_indicator (measurableSet_rect hs), kappa, rect]
  rw [setIntegral_prod_mul (fun x : Multiplicative ℝ => f x.toAdd) (fun _ => B.age)]
  change (∫ x in B.band.region, f x) * _ = _
  rw [setIntegral_const, smul_eq_mul]
  ring

lemma integral_mul_profile (f : ℝ → ℝ) :
    ∫ z : TimeGroup G, f z.1.toAdd * B.profile z ∂kappa G =
      B.age * ∫ x in B.band.region, f x := by
  simp [profile, B.integral_mul_bar f]

lemma moment_bar (hs : MeasurableSet s) :
    (B.bar hs).moment = B.moment * (haarProb G).real s := by
  rw [Profile.moment, B.integral_mul_bar Real.exp, FBand.region,
    ← intervalIntegral.integral_of_le B.band.lt.le, integral_exp]
  rfl

lemma moment_profile : (B.profile (G := G)).moment = B.moment := by
  simp [profile, moment_bar]

end OAI.NumberTheory.Langlands.ArithmeticIntersections.Box
