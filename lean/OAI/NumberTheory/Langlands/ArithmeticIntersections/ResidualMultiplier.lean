module

public import OAI.NumberTheory.Langlands.ArithmeticIntersections.FullLaw
public import OAI.NumberTheory.Langlands.ArithmeticIntersections.CentralMeasure
import OAI.NumberTheory.Langlands.ArithmeticIntersections.ModePositive
import OAI.NumberTheory.Langlands.BetaTest

/-!
# Positive multipliers from residual laws
-/

@[expose] public section

noncomputable section

namespace OAI.NumberTheory.Langlands.ArithmeticIntersections

open _root_.MeasureTheory Function Filter TimeGroup
open scoped ENNReal NNReal ComplexConjugate

variable {G : Type*} [Group G] [TopologicalSpace G] [IsTopologicalGroup G]
  [CompactSpace G] [MeasurableSpace G] [BorelSpace G]

open ProbabilityTheory
open scoped ComplexOrder ContDiff

/-- Sends nonnegative trigonometric polynomials to nonnegative polynomials,
scaling each X-component by d X. -/
def PositiveTrigMultiplier (d : UDual G → ℂ) : Prop :=
  ∀ (s : Finset (UDual G)) (a : (X : UDual G) → X.Mat),
    (∀ g, 0 ≤ ∑ X ∈ s, X.poly (a X) g) →
      ∀ g, 0 ≤ ∑ X ∈ s, d X * X.poly (a X) g

theorem IsCentralMeasure.positive {μ : Measure G} [IsFiniteMeasure μ]
    (h : IsCentralMeasure μ) : PositiveTrigMultiplier (charMoment μ) := by
  intro s a ha g
  simp_rw [← h.integral_poly_mul]
  rw [← integral_finsetSum]
  · exact integral_nonneg fun x => ha _
  intro X _
  exact (by fun_prop : Continuous _).integrable_of_hasCompactSupport (HasCompactSupport.of_compactSpace _)

namespace PositiveTrigMultiplier

omit [IsTopologicalGroup G] [CompactSpace G] [MeasurableSpace G] [BorelSpace G] in
theorem add {c d : UDual G → ℂ} (hc : PositiveTrigMultiplier c) (hd : PositiveTrigMultiplier d) :
    PositiveTrigMultiplier (fun X => c X + d X) := by
  intro s a ha g
  simp only [add_mul, Finset.sum_add_distrib]
  exact add_nonneg (hc s a ha g) (hd s a ha g)

end PositiveTrigMultiplier

variable {S : Set Nat.Primes} {h : Nat.Primes → Measure G} {k : Kernel ℝ G} {f : ℝ → ℝ}

omit [IsTopologicalGroup G] [CompactSpace G] in
theorem HasResidualLaw.rate_integrable (hk : HasResidualLaw S h k)
    (hf : ContDiff ℝ ∞ f) (hc : HasCompactSupport f) (hz : f 0 = 0) (X) :
    Integrable (fun x => (f x : ℂ) * charMoment (k x) X) (betaMeasure S) :=
  letI := hk.prob
  integrable_mul_charMoment (integrable_betaMeasure_of_test S hf hc hz).ofReal k X

theorem HasResidualLaw.positive (hk : HasResidualLaw S h k)
    (hf : ContDiff ℝ ∞ f) (hc : HasCompactSupport f) (hz : f 0 = 0) (hn : 0 ≤ f) :
    PositiveTrigMultiplier (fun X => ∫ x, (f x : ℂ) * charMoment (k x) X ∂betaMeasure S) := by
  have := hk.prob
  intro s a ha g
  simp_rw [← integral_mul_const]
  rw [← integral_finsetSum]
  · apply integral_nonneg
    intro x
    simp only [mul_assoc, ← Finset.mul_sum]
    exact mul_nonneg (by exact_mod_cast hn x) ((hk.central x).positive s a ha g)
  exact fun X _ => (hk.rate_integrable hf hc hz X).mul_const _

open Classical in
theorem IsSpectrum.positive_retained (hs : IsSpectrum S h)
    (hc : HasCompactSupport f) (hn : 0 ≤ f) :
    PositiveTrigMultiplier (fun X =>
      ∑' m, if m.1 ∉ S then (primeWeight m : ℂ) * f (primeTime m) * traceCoeff h X m else 0) := by
  have := hs.prob
  intro s a ha g
  let t := (finite_support_comp_primeTime hc).toFinset
  have ht (X) (m) (hm : m ∉ t) :
      (if m.1 ∉ S then (primeWeight m : ℂ) * f (primeTime m) * traceCoeff h X m else 0) = 0 := by
    have : f (primeTime m) = 0 := by simpa [t] using hm
    simp [this]
  simp_rw [tsum_eq_sum (ht _), Finset.sum_mul]
  rw [Finset.sum_comm]
  apply Finset.sum_nonneg
  intro m _
  by_cases hm : m.1 ∉ S
  · simp only [ite_eq_left hm, mul_assoc, ← Finset.mul_sum, traceCoeff_eq_charMoment]
    exact mul_nonneg (by exact_mod_cast (primeWeight_pos m).le) (mul_nonneg
      (by exact_mod_cast hn _) (((hs.central _ hm).map_pow _).positive s a ha g))
  · simp only [ite_eq_right hm, zero_mul, Finset.sum_const_zero, le_rfl]

open Classical in
theorem HasResidualLaw.positive_add (hk : HasResidualLaw S h k) (hs : IsSpectrum S h)
    (hf : ContDiff ℝ ∞ f) (hc : HasCompactSupport f) (hz : f 0 = 0) (hn : 0 ≤ f) :
    PositiveTrigMultiplier (fun X =>
      (∫ x, (f x : ℂ) * charMoment (k x) X ∂betaMeasure S) +
      ∑' m, if m.1 ∉ S then (primeWeight m : ℂ) * f (primeTime m) * traceCoeff h X m else 0) :=
  (hk.positive hf hc hz hn).add (hs.positive_retained hc hn)

end OAI.NumberTheory.Langlands.ArithmeticIntersections
