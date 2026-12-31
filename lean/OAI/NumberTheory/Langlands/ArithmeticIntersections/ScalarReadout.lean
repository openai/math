module

public import OAI.NumberTheory.Langlands.ArithmeticIntersections.ScalarEnergy
public import OAI.NumberTheory.Langlands.ArithmeticIntersections.PairUnique
import OAI.NumberTheory.Langlands.ArithmeticIntersections.SpectraKernel
import OAI.NumberTheory.Langlands.ArithmeticIntersections.SignedClosure
import OAI.NumberTheory.Langlands.ArithmeticIntersections.ThetaClosure
import OAI.NumberTheory.Langlands.ArithmeticIntersections.ScalarPair
import OAI.Analysis.Langlands.CorrConv
import OAI.NumberTheory.Langlands.TimeGroup.Measure
import OAI.NumberTheory.Langlands.PrimeSummable
import Mathlib.NumberTheory.LSeries.ZetaZeros

/-!
# Both scalar readouts

P1 scalar:spectrum and modes:pulse in a reader-facing package.
-/

@[expose] public section

noncomputable section

namespace OAI.NumberTheory.Langlands.ArithmeticIntersections

open Analysis.Langlands

open Set _root_.MeasureTheory SchwartzMap
open scoped Classical ComplexConjugate ContDiff Real

variable {S : Set Nat.Primes}

/-- Convergence clauses for a timeKernel expression. -/
structure TimeCovered (S : Set Nat.Primes) (b : Nat.Primes × ℕ+ → ℂ) (f : ℝ → ℂ) : Prop where
  pole : Integrable (fun x => ((Real.exp (x / 2) + Real.exp (-x / 2) : ℝ) : ℂ) * f x)
  primes : Summable (fun m : Nat.Primes × ℕ+ =>
    if m.1 ∈ S then 0 else (primeWeight m : ℂ) *
      (b m * f (primeTime m) + conj (b m) * f (-primeTime m)))

lemma timeCovered {b : Nat.Primes × ℕ+ → ℂ} {f : ℝ → ℂ}
    (hf : Continuous f) (hc : HasCompactSupport f) : TimeCovered S b f := by
  refine ⟨integrable_pole hf hc, summable_of_hasFiniteSupport ?_⟩
  obtain ⟨s, hs⟩ := exists_primeFinset hc
  refine s.finite_toSet.subset fun m hm => ?_
  by_contra he
  obtain ⟨hx, hy⟩ := hs m he
  exact hm (by simp [image_eq_zero_of_notMem_tsupport hx, image_eq_zero_of_notMem_tsupport hy])

set_option backward.isDefEq.respectTransparency.types false in
/-- Convergence in scalarCross, the disjoint energy term. -/
lemma scalarCross_sound {U V : ℝ → ℝ} (hu : IsSignal U) (hv : IsSignal V) (S : Set Nat.Primes) :
    (∀ x, Integrable (fun y => U y * V (y + x))) ∧
    TimeCovered S 1 (fun x => ((∫ y, U y * V (y + x) : ℝ) : ℂ)) := by
  constructor
  · intro x
    exact integrable_mulCorr (G := Multiplicative ℝ) volume hu hv x
  · apply timeCovered
    · apply Complex.continuous_ofReal.comp
      exact hu.continuous_mulCorr (G := Multiplicative ℝ) (μ := volume) hv
    · have h := hu.mulCorr (G := Multiplicative ℝ) (μ := volume) hv
      exact h.hasCompactSupport.comp_left (g := Complex.ofReal) Complex.ofReal_zero

/-- Well-definedness of scalarResidual including gamma log derivative on the line. -/
lemma scalarResidual_sound (h : IsSparse S) (t : ℝ) :
    DifferentiableAt ℂ Complex.Gammaℝ (1 / 2 + Complex.I * t) ∧
    Complex.Gammaℝ (1 / 2 + Complex.I * t) ≠ 0 ∧
    Summable (fun m : Nat.Primes × ℕ+ =>
      if m.1 ∈ S then primeWeight m * Real.cos (t * primeTime m) else 0) := by
  have hn : Complex.Gammaℝ (1 / 2 + Complex.I * t) ≠ 0 :=
    Complex.Gammaℝ_ne_zero_of_re_pos (by simp)
  refine ⟨?_, hn, ?_⟩
  · rw [← inv_inv Complex.Gammaℝ]
    exact
      (Complex.differentiable_Gammaℝ_inv _).inv (inv_ne_zero hn)
  · have hs : Summable ({m : Nat.Primes × ℕ+ | m.1 ∈ S}.indicator primeWeight) :=
      summable_subtype_iff_indicator.mp h.summable_primeWeight
    refine hs.of_norm_bounded fun m => ?_
    by_cases hm : m.1 ∈ S
    · have hp := (primeWeight_pos m).le
      simp only [ite_eq_left hm, indicator_of_mem (show m ∈ {m : Nat.Primes × ℕ+ | m.1 ∈ S} from hm),
        Real.norm_eq_abs, abs_mul, abs_of_nonneg hp]
      exact mul_le_of_le_one_right hp (Real.abs_cos_le_one _)
    · simp [hm]

/-- A tempered extension of the kernel, Fourier transform the signed measure
`μ - ν`, tested on Schwartz functions. Convention: `fhat x = angFT f (-x)`. -/
def FourierReadout (S : Set Nat.Primes) (a : ℝ) (b : Nat.Primes × ℕ+ → ℂ)
    (μ ν : Measure ℝ) : Prop :=
  ∃ k : 𝓢(ℝ, ℂ) →L[ℂ] ℂ,
    (∀ f : 𝓢(ℝ, ℂ), HasCompactSupport (⇑f) →
      TimeCovered S b f ∧ k f = timeKernel S a b f) ∧
    ∀ f : 𝓢(ℝ, ℂ),
      Integrable (⇑f) μ ∧ Integrable (⇑f) ν ∧
      (∀ x : ℝ, LaplaceIntegrable f (Complex.I * ↑(-x))) ∧
      ∃ fhat : 𝓢(ℝ, ℂ),
        (∀ x : ℝ, fhat x = angFT f (-x)) ∧
        k fhat = (∫ t, f t ∂μ) - ∫ t, f t ∂ν

lemma IsSignedSpectrum.fourierReadout {a : ℝ} {b : Nat.Primes × ℕ+ → ℂ} {μ ν : Measure ℝ}
    (h : IsSignedSpectrum S a b μ ν) : FourierReadout S a b μ ν := by
  have := h.pos
  have := h.neg
  obtain ⟨k, hker, hk⟩ := h.tempered
  refine ⟨k, fun f hf => ⟨timeCovered f.continuous hf, hker f hf⟩, fun f =>
    ⟨f.integrable, f.integrable, fun x => (laplaceIntegrable_I_mul _).mpr f.integrable,
      negFTCLM f, negFTCLM_apply f, ?_⟩⟩
  apply mul_left_cancel₀ (show (2 * (π : ℝ) : ℂ) ≠ 0 by
    exact_mod_cast ne_of_gt (by positivity : 0 < 2 * π))
  have e : angFT (negFTCLM f) = fun t => (2 * (π : ℝ) : ℂ) * f t := by
    rw [← coe_angFTCLM, angFTCLM_negFTCLM]
    ext t : 1
    change (2 * π) • f t = _
    rw [Complex.real_smul]
    push_cast
    rfl
  rw [hk, e, integral_const_mul, integral_const_mul, mul_sub]

def scalarZ0 : Set ℝ :=
  {t | riemannZeta (1 / 2 + Complex.I * t) = 0}

lemma scalarZ0_facts : IsClosed scalarZ0 ∧ IsDiscrete scalarZ0 ∧ 0 ∉ scalarZ0 := by
  let L (t : ℝ) : ℂ := 1 / 2 + Complex.I * t
  have hc : Continuous L := by unfold L; fun_prop
  have hi : Function.Injective L := fun _ _ h =>
    Complex.ofReal_injective (mul_left_cancel₀ Complex.I_ne_zero (add_left_cancel h))
  refine ⟨isClosed_riemannZetaZeros.preimage hc,
    isDiscrete_riemannZetaZeros.preimage hc.continuousOn hi, ?_⟩
  change riemannZeta (L 0) ≠ 0
  let := thetaTheory
  simpa [L] using ThetaTheory.zeta_ne_zero

/-- Content for the pair of scalar results. Uses a decomposition of the signed measure
as `μ - ν`; `μ + ν` bounds variation. `weightMeasure volume r` uses `max(r, 0)` as
density, so that the difference is `M - r dt`. -/
def ScalarReadout (S : Set Nat.Primes) : Prop :=
  let r := scalarResidual S
  IsClosed scalarZ0 ∧ IsDiscrete scalarZ0 ∧ 0 ∉ scalarZ0 ∧
  ContDiff ℝ ∞ r ∧
  ∃ M : Measure ℝ,
    let μ := M + weightMeasure volume (fun t => -r t)
    let ν := weightMeasure volume r
    M.support ⊆ scalarZ0 ∧
    HasUnitBound M (fun t => Real.log (2 + |t|)) ∧
    HasUnitBound (μ + ν) (fun t => Real.log (2 + |t|)) ∧
    FourierReadout S 1 1 μ ν

lemma ScalarSpectrum.readout {M : Measure ℝ} (h : ScalarSpectrum S M)
    (hs : IsSparse S) : ScalarReadout S := by
  obtain ⟨h1,h2,h3⟩ := scalarZ0_facts
  have hp := h.to_pair hs
  exact ⟨h1, h2, h3, hp.smooth, M, fun t => h.zeros t, h.growth,
    hp.variation_bound, hp.signed.fourierReadout⟩

/-- P1 scalar:spectrum (left) and modes:pulse (right). See `scalarCross_sound` and
`scalarResidual_sound` for convergence and definedness. -/
theorem ScalarEnergy.readout {E : (ℝ → ℝ) → ENNReal}
    (h : ScalarEnergy S E) (hs : IsSparse S)
    (he : (∀ u > 0, E (pulse (1 / 2) u) ≠ ⊤) ∨ (∃ a > 0, E (pulse 1 a) ≠ ⊤)) :
    ScalarReadout S := by
  have hr : ∃ M, ScalarSpectrum S M := by
    rcases he with h₁ | ⟨a, ha, hea⟩
    · exact h.spectrum hs h₁
    let := signedTheory
    exact SignedTheory.scalar hs (.inr ⟨a, ha, h.scalarPacked 1 a hea⟩)
  obtain ⟨_, hm⟩ := hr
  exact hm.readout hs

/-- The harmless 1 in the moment factor. -/
lemma sparse_iff_logPrime_moments (S : Set Nat.Primes) :
    IsSparse S ↔ ∀ n : ℕ, Summable (fun p : S ↦ Real.exp (-logPrime p / 2) * logPrime p ^ n) := by
  constructor
  · intro h n
    refine (h n).of_nonneg_of_le (fun p => ?_) fun p => ?_
    · have := logPrime_pos p.1
      positivity
    · exact mul_le_mul_of_nonneg_left
        (pow_le_pow_left₀ (logPrime_pos _).le (le_add_of_nonneg_left zero_le_one) n)
        (Real.exp_pos _).le
  · intro h n
    let C := (Real.log 2)⁻¹ + 1
    refine ((h n).mul_right (C ^ n)).of_nonneg_of_le (fun p => ?_) fun p => ?_
    · have := logPrime_pos p.1
      positivity
    · rw [mul_assoc, ← mul_pow]
      have hx := logPrime_pos p.1
      refine mul_le_mul_of_nonneg_left (pow_le_pow_left₀ (by positivity) ?_ n)
        (Real.exp_pos _).le
      rw [show C = _ + _ from rfl, mul_add, mul_one, ← div_eq_mul_inv]
      exact add_le_add_left
        ((one_le_div (Real.log_pos (by norm_num))).mpr (log_two_le_logPrime _)) _

end OAI.NumberTheory.Langlands.ArithmeticIntersections
