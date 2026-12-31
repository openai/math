module

import OAI.NumberTheory.Langlands.ArithmeticIntersections.CharMoment
public import OAI.NumberTheory.Langlands.ArithmeticIntersections.Spectrum
public import OAI.NumberTheory.Langlands.Oscillation
import OAI.NumberTheory.Langlands.Beta
import OAI.NumberTheory.Langlands.URep.URepBasic
import Mathlib.Probability.Kernel.MeasurableIntegral

/-!
# Inversion of the residual density
-/

@[expose] public section
noncomputable section

open Complex MeasureTheory Set Filter
open scoped Real ComplexConjugate Topology

set_option autoImplicit false

namespace OAI.NumberTheory.Langlands.ArithmeticIntersections

open ProbabilityTheory

variable {G : Type*} [Group G] [TopologicalSpace G] [MeasurableSpace G]


variable [OpensMeasurableSpace G]

lemma measurable_charMoment {X : Type*} [MeasurableSpace X]
    (ω : Kernel X G) (ρ : UDual G) :
    Measurable (fun x ↦ charMoment (ω x) ρ) :=
  ρ.urep.continuous_char.measurable.stronglyMeasurable.integral_kernel.measurable.div_const _

variable {S : Set Nat.Primes} {h : Nat.Primes → Measure G} {ω : Kernel ℝ G}

/-- The variation formula inverted on a Fourier pair. -/
lemma inversion_of_variation
    {b : ℝ → ℂ} {r : ℝ → ℝ}
    (hs : IsSparse S) (mb : Measurable b) (hb : ∀ x, ‖b x‖ ≤ 1)
    (hr : ∀ t, r t = r 0 -
      2 * (∫ x, (exp (-I * t * x) - 1) * b x ∂betaMeasure S).re)
    {f g : ℝ → ℂ} (hi : Inverts f g) :
    HasIntegralValue volume (fun t ↦ g t * r t)
      (2 * π * (r 0 * f 0 -
        (∫ x, (f x - f 0) * b x ∂betaMeasure S) -
        (∫ x, (f (-x) - f 0) * conj (b x) ∂betaMeasure S))) := by
  have hm : HasLogOsc (betaMeasure S) :=
    ⟨betaMeasure_ae_pos S, hs.integrable_beta_id, hs.integral_beta_min_bound⟩
  have hp := hi.osc hm measurable_id' (fun _ ↦ rfl) mb hb
  have hn := hi.osc hm (d := fun x ↦ -x) (by fun_prop) (fun _ ↦ abs_neg _)
    (k := fun x ↦ conj (b x)) (by fun_prop)
    (fun x ↦ (Complex.norm_conj _).trans_le (hb x))
  refine (((hi.zero.const_mul (r 0)).sub hp).sub hn).congr
    (fun t ↦ ?_) (by ring)
  rw [hr t]
  rw [ofReal_sub, ← Complex.add_conj, ← integral_conj]
  push_cast
  simp only [map_mul, map_sub, map_one, ← exp_conj, map_neg, conj_I, conj_ofReal,
    neg_neg, neg_mul, mul_neg]
  ring

/-- The variation formula inverted on a Fourier pair. -/
lemma HasResidualLaw.inversion
    (hw : HasResidualLaw S h ω) (hs : IsSparse S)
    (ρ : UDual G) {f g : ℝ → ℂ} (hi : Inverts f g) :
    HasIntegralValue volume (fun t ↦ g t * modeResidual S h ρ t)
      (2 * π * (modeResidual S h ρ 0 * f 0 -
        (∫ x, (f x - f 0) * charMoment (ω x) ρ ∂betaMeasure S) -
        (∫ x, (f (-x) - f 0) * conj (charMoment (ω x) ρ) ∂betaMeasure S))) := by
  have := hw.prob
  exact inversion_of_variation hs (measurable_charMoment ω ρ)
    (fun _ ↦ norm_charMoment_le _ _) (hw.variation ρ) hi

end OAI.NumberTheory.Langlands.ArithmeticIntersections

