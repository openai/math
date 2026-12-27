module

public import OAI.NumberTheory.BirchSwinnertonDyer.BSDSpec.Trace.Sums.Zeta.Bins
public import OAI.NumberTheory.BirchSwinnertonDyer.BSD.P1.PrimeCorr
import OAI.NumberTheory.BirchSwinnertonDyer.BSD.P1.ArchTime.ArchTime
import OAI.NumberTheory.BirchSwinnertonDyer.BSD.P1.Formula


@[expose] public noncomputable section

namespace OAI.NumberTheory.BirchSwinnertonDyer.BSDSpec.Trace.Sums.Zeta

open BSD BSD.P1 BSD.Common Real MeasureTheory
open Set hiding center
open scoped Classical

variable {K : Type} [Field K] [NumberField K] [IsGalois ℚ K] (r : Irr Gal(K/ℚ))
  {D : ℝ}

def ticket [Places K] (p : Probe D) (j : PrimeIndex) : ℝ :=
  (p.c * (↑(log j.1 * exp (-primeTime j)) * (frobLaw K j.1 j.2).expect r.char *
    p.modulated (primeTime j - log p.X))).re

private def arch (p : Probe D) : ℝ :=
  (∫ y, p.test (center y) * archLogDeriv r (center y)).re / π

section Time
open ArchTime
variable (p : Probe D)

private lemma multt_bound {t : ℝ} (ht : 1 ≤ t) :
    ‖multt r t‖ ≤ 2 * r.d := by
  have hd : (r.d : ℝ) = r.artin.dPlus + (r.artin.dMinus : ℝ) := by exact_mod_cast ArchTime.dim r
  rw [multt, norm_div, hd]
  rw [mul_comm (2:ℝ), ← div_inv_eq_mul _ (2:ℝ)]
  gcongr
  · apply (norm_add_le ..).trans
    rw [norm_mul, Complex.norm_natCast, Complex.norm_natCast, Complex.norm_exp]
    exact add_le_add le_rfl (mul_le_of_le_one_left (by positivity)
      (exp_le_one_iff.mpr (by simp; linarith)))
  · apply le_trans _ (norm_sub_norm_le ..)
    simp [Complex.norm_exp]
    have := add_one_le_exp (2*t)
    rw [exp_neg]
    have : (exp (2*t))⁻¹ ≤ (2:ℝ)⁻¹ := by gcongr; linarith
    linarith

private lemma vanishes (hp : p.Right) :
    ∫ y, p.test (center y) = 0 := by
  simpa [Probe.pos, Probe.modulated, p.left hp (-log p.X) (by simp)]
    using p.inversion hp 0 le_rfl

private lemma pulse (hp : p.Right) (t : ℝ) (ht : 0 ≤ t) :
    (∫ y, Complex.exp (-center y * t) * p.test (center y)) =
      ↑(2 * π * exp (-t)) * (p.c * p.modulated (t - log p.X)) := by
  have e (y : ℝ) : -center y * t = (-1/2)*t + -Complex.I * y * t := by unfold center; ring
  simp only [e, Complex.exp_add, mul_assoc (Complex.exp _), integral_const_mul, p.inversion hp t ht, Probe.pos]
  push_cast
  rw [show -(t:ℂ) = (-1/2)*t + (-1/2)*t by ring, Complex.exp_add]
  ring

private lemma beat_bound (hp : p.Right) {t : ℝ} (ht : 0 < t) :
    ‖beat r (fun y ↦ p.test (center y)) t‖ ≤
      2 * r.d * (2 * π * (exp D / p.X)) * ‖p.f (t - log p.X)‖ := by
  rw [beat_eq p.test_integrable r ht, vanishes p hp, pulse p hp t ht.le, mul_zero, mul_zero,
    zero_sub, norm_neg, norm_mul, norm_mul, Complex.norm_real, Real.norm_of_nonneg (by positivity),
    norm_mul, p.unit, p.norm_modulated, one_mul, ← mul_assoc]
  by_cases h : p.f (t - log p.X) = 0
  · simp [h]
  have hl := (p.supp h).1
  gcongr
  · unfold Probe.Right at hp
    exact multt_bound r (by linarith)
  · rw [← exp_log p.X_pos, ← exp_sub, exp_le_exp]; linarith

private lemma arch_bound (hp : p.Right) :
    |arch r p| ≤ 4 * exp D * √(2*D) * (r.d * p.R / p.X) := by
  unfold arch
  rw [pairing p.test_integrable p.log_integrable, vanishes p hp, zero_mul, zero_add,
    abs_div, abs_of_pos pi_pos, div_le_iff₀ pi_pos]
  let A := 2 * r.d * (2 * π * (exp D / p.X))
  have := p.X_pos
  have hA : 0 ≤ A := by unfold A; positivity
  have hi : Integrable (fun t ↦ A * ‖p.f (t - log p.X)‖) :=
    (p.fshort.integrable.comp_sub_right _).norm.const_mul _
  apply (Complex.abs_re_le_norm _).trans
  refine (norm_integral_le_of_norm_le hi.integrableOn ?_).trans ?_
  · filter_upwards [ae_restrict_mem measurableSet_Ioi] with t ht using beat_bound r p hp ht
  · apply (setIntegral_le_integral hi (.of_forall fun _ ↦ by positivity)).trans
    rw [integral_const_mul, integral_sub_right_eq_self (fun t ↦ ‖p.f t‖)]
    exact (mul_le_mul_of_nonneg_left p.l1 hA).trans_eq (by unfold A; ring)

end Time

variable [Places K]

private lemma prime_integral (p : Probe D) (hp : p.Right) (j : PrimeIndex) :
    (∫ y, p.test (center y) * primeTerm r j (center y)).re / π = 2 * ticket r p j := by
  let C := (frobLaw K j.1 j.2).expect r.char * log j.1
  have he (y : ℝ) : p.test (center y) * primeTerm r j (center y) =
      C * (Complex.exp (-center y * primeTime j) * p.test (center y)) := by
    rw [primeTerm]
    unfold C primeTime
    ring
  simp only [he, integral_const_mul]
  rw [pulse p hp _ (primeTime_pos j).le, div_eq_iff pi_ne_zero, ticket, mul_right_comm _ _ π,
    ← Complex.re_ofReal_mul]
  congr 1
  unfold C
  simp only [Complex.ofReal_mul, Complex.ofReal_ofNat]
  ring

private lemma formula (p : Probe D) (hp : p.Right) :
    2 * ((∑' j, ticket r p j) -
      (p.c * ((if r = 1 then 1 else 0) * hat p.f p.ξ)).re) =
        (if r = 1 then 2 * (p.plus 0).re else 0) + arch r p - zeros r p := by
  have h := signedOrder_formula r p.test_diff p.test_symm p.test_bound
  simp only [prime_integral r p hp, p.test_endpoints] at h
  unfold arch zeros
  rw [mul_sub, ← tsum_mul_left, h.tsum_eq]
  split <;> simp
  ring

lemma ticket_estimate (hD : 1 ≤ D) :
    ∃ A : ℝ, 0 < A ∧ ∀ (K : Type) [Field K] [NumberField K]
      [IsGalois ℚ K] [Places K] (r : Irr Gal(K/ℚ)) (p : Probe D), p.Right →
      |(∑' j, ticket r p j) - (p.c * ((if r = 1 then 1 else 0) * hat p.f p.ξ)).re| ≤
        A * p.bill K := by
  obtain ⟨B,hB,hb⟩ := zeros_bound hD
  refine ⟨(6 * exp D * √(2*D) + B)/2, by positivity, fun K _ _ _ _ r p hp ↦ ?_⟩
  have := p.X_pos
  have := p.R0
  have he : ∀ a : ℝ, a ≤ p.H K → a * p.R / p.X ≤ p.bill K := by
    intro a ha
    unfold Probe.bill
    have := p.scale0
    have := p.H1 K
    gcongr
    · exact p.le_scale
    · exact sqrt_le_iff.mpr ⟨by positivity, by nlinarith [p.one_le]⟩
  have ha : |arch r p| ≤ 4 * exp D * √(2*D) * p.bill K := by
    apply (arch_bound r p hp).trans
    gcongr
    exact he _ (p.d_le r)
  apply le_of_mul_le_mul_left _ (by norm_num : (0:ℝ) < 2)
  have h2 : |(2:ℝ)| = 2 := by norm_num
  rw [← h2, ← abs_mul, formula r p hp, h2]
  have hc : |if r = 1 then 2 * (p.plus 0).re else 0| ≤
      2 * (exp D * √(2*D) * p.bill K) := by
    have := p.bill0 K
    split
    · rw [abs_mul, h2]
      gcongr
      apply ((Complex.abs_re_le_norm _).trans p.plus_zero).trans
      rw [mul_div_assoc]
      gcongr
      simpa using he 1 (p.H1 K)
    · rw [abs_zero]
      positivity
  exact ((abs_sub _ _).trans (add_le_add
    ((abs_add_le _ _).trans (add_le_add hc ha)) (hb K r p))).trans_eq (by ring)

end OAI.NumberTheory.BirchSwinnertonDyer.BSDSpec.Trace.Sums.Zeta
