module

public import OAI.NumberTheory.Langlands.ArithmeticIntersections.Bits.Round
public import Mathlib.MeasureTheory.Function.ConditionalExpectation.Basic

/-!
# Correlating with a missed target
-/

@[expose] public noncomputable section

namespace OAI.NumberTheory.Langlands.ArithmeticIntersections.Bits
open Filter MeasureTheory
open scoped Topology ENNReal

open Cardinal

variable {Ω J I : Type} {m : MeasurableSpace Ω} [mΩ : MeasurableSpace Ω] {μ : Measure Ω}
  [IsProbabilityMeasure μ]

open Classical in
/-- Sign of a set: +1 inside, -1 outside. -/
def sign (A : Set Ω) (x : Ω) : ℝ := if x ∈ A then 1 else -1

omit mΩ in
lemma abs_sign (A : Set Ω) (x : Ω) : |sign A x| = 1 := by
  by_cases hx : x ∈ A <;> simp [sign, hx]

lemma sign_meas {A : Set Ω} (ha : MeasurableSet A) : Measurable (sign A) :=
  .ite ha measurable_const measurable_const

lemma sign_mem {A : Set Ω} (ha : MeasurableSet A) : MemLp (sign A) 2 μ :=
  MemLp.of_bound (sign_meas ha).aestronglyMeasurable 1
    (.of_forall fun x => (abs_sign A x).le)

lemma sign_int {A : Set Ω} (ha : MeasurableSet A) : Integrable (sign A) μ :=
  (sign_mem ha).integrable (by norm_num)

omit [IsProbabilityMeasure μ] in
lemma integral_sign {A : Set Ω} (ha : MeasurableSet A)
    {f : Ω → ℝ} (hf : Integrable f μ) :
    ∫ x, f x * sign A x ∂μ = (∫ x in A, f x ∂μ) - ∫ x in Aᶜ, f x ∂μ := by
  classical
  have e : (fun x => f x * sign A x) = A.piecewise f (-f) := by
    ext x; by_cases hx : x ∈ A <;> simp [sign, hx]
  rw [e, integral_piecewise ha hf.integrableOn hf.neg.integrableOn]
  simp [sub_eq_add_neg, integral_neg]

/-- Half the residual of the target sign from the old σ-field.
All bounds everywhere convenient for purification. -/
private lemma residual (μ : Measure Ω) [IsProbabilityMeasure μ]
    (hm : m ≤ mΩ)
    {A : Set Ω} (ha : MeasurableSet A) :
    ∃ f, Measurable f ∧ (∀ x, |f x| ≤ 1) ∧
      (∀ D, MeasurableSet[m] D → ∫ x in D, f x ∂μ = 0) ∧
      ((∫ x, f x * sign A x ∂μ) = 0 → ∃ B, MeasurableSet[m] B ∧ A =ᵐ[μ] B) := by
  let g := μ[sign A | m]
  let p x := max (-1) (min 1 (g x))
  have pg : p =ᵐ[μ] g := by
    have l : (fun _ => -1) ≤ᵐ[μ] g := by
      rw [← condExp_const (μ := μ) hm]
      exact condExp_mono (integrable_const _) (sign_int ha)
        (.of_forall fun x => (abs_le.mp (abs_sign A x).le).1)
    have r : g ≤ᵐ[μ] (fun _ => 1) := by
      rw [← condExp_const (μ := μ) hm]
      exact condExp_mono (sign_int ha) (integrable_const _)
        (.of_forall fun x => (abs_le.mp (abs_sign A x).le).2)
    filter_upwards [l, r] with x hl hr
    exact (congrArg _ (min_eq_right hr)).trans (max_eq_right hl)
  have lp x : -1 ≤ p x := le_max_left ..
  have rp x : p x ≤ 1 := max_le (by norm_num) (min_le_left ..)
  have mp : Measurable[m] p :=
    measurable_const.max (measurable_const.min stronglyMeasurable_condExp.measurable)
  have ip : Integrable p μ := integrable_condExp.congr pg.symm
  let f x := (sign A x - p x) / 2
  have mf : Measurable f := ((sign_meas ha).sub (mp.mono hm le_rfl)).div_const _
  have lf x : |f x| ≤ 1 := by
    unfold f
    rw [abs_le]
    constructor <;> linarith [abs_le.mp (abs_sign A x).le, lp x, rp x]
  refine ⟨f, mf, lf, fun D hD => ?_, fun h => ?_⟩
  · have cd : ∫ x in D, p x ∂μ = _ :=
      (integral_congr_ae (ae_restrict_of_ae pg)).trans (setIntegral_condExp hm (sign_int ha) hD)
    unfold f
    rw [integral_div, integral_sub (sign_int ha).integrableOn ip.integrableOn,
      cd, sub_self, zero_div]
  · have fi : MemLp f 2 μ := MemLp.of_bound mf.aestronglyMeasurable _ (.of_forall lf)
    have nn (x) : 0 ≤ f x * sign A x := by
      rcases (abs_eq zero_le_one).mp (abs_sign A x) with e | e <;>
        simp only [f, e] <;> linarith [lp x, rp x]
    have z := (integral_eq_zero_iff_of_nonneg_ae (.of_forall nn)
      (fi.integrable_mul (sign_mem ha))).mp h
    refine ⟨_, measurableSet_eq_fun mp (measurable_const (a := (1 : ℝ))), ?_⟩
    filter_upwards [z] with x hx
    by_cases hxA : x ∈ A <;> simp [sign, f, hxA] at hx ⊢ <;> linarith

lemma hit {s : J → Ω → ℝ} (hs : Stock μ s) (unc : ℵ₀ < #J)
    (hm : m ≤ mΩ) (hi : #I < #J) (E : I → Set Ω)
    (he : ∀ i, MeasurableSet[m] (E i))
    {A : Set Ω} (ha : MeasurableSet A) :
    ∃ X, MeasurableSet X ∧ (∀ i, ∫ x in E i, sign X x ∂μ = 0) ∧
      ((∫ x, sign X x * sign A x ∂μ) = 0 → ∃ B, MeasurableSet[m] B ∧ A =ᵐ[μ] B) := by
  obtain ⟨f, mf, lf, zf, hf⟩ := residual μ hm ha
  have lt : #(I ⊕ Bool) < #J := by
    simpa using add_lt_of_lt unc.le hi
      (mk_le_aleph0 (α := Bool) |>.trans_lt unc)
  obtain ⟨g, mg, lg, pg⟩ := hs.purify unc lt
    (Sum.elim E (fun b => if b then A else Aᶜ))
    (Sum.rec (fun i => hm _ (he i)) (by rintro (_|_); exact ha.compl; exact ha)) f mf lf
  let X := {x | g x = 1}
  have mx : MeasurableSet X := measurableSet_eq_fun mg measurable_const
  have e : sign X = g := by
    ext x
    rcases (abs_eq zero_le_one).mp (lg x) with h | h <;> norm_num [X, sign, h]
  refine ⟨X, mx, fun i => ?_, fun h => hf ?_⟩
  · rw [e]
    exact (pg (.inl i)).trans (zf _ (he i))
  · rw [integral_sign ha (sign_int mx), e] at h
    have ig := Integrable.of_bound (μ := μ) mf.aestronglyMeasurable 1 (.of_forall lf)
    rw [integral_sign ha ig, ← h]
    exact congrArg₂ _ (pg (.inr true)).symm (pg (.inr false)).symm

end OAI.NumberTheory.Langlands.ArithmeticIntersections.Bits
