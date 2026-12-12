module

public import OAI.NumberTheory.ExtendedRiemannHypothesis.Pressure.Tag.Valuation
public import OAI.NumberTheory.ExtendedRiemannHypothesis.Pressure.Tag.Integral
import OAI.NumberTheory.ExtendedRiemannHypothesis.Pressure.Tag.ArtinHasse

/-!
# The Dwork slope

The Dwork splitting function is integral after scaling at the precise slope
`(p - 1)/p²`. Here we prove this as integrality of
`exp(π(S X - S^p X^p))` for local comparison data.
-/

noncomputable section
namespace OAI.NumberTheory.ExtendedRiemannHypothesis.LocalData

open PowerSeries

variable {R K : Type} [CommRing R] [Field K] [CharZero K] {p : ℕ} [hp : Fact p.Prime]
  (D : LocalData R K p) {v : AbsoluteValue K ℝ}

public lemma integral_exp_zero (hv : IsNonarchimedean v) (hv' : v p < 1) :
    IntegralSeries v (D.exp 0) := by
  refine IntegralSeries.univariate.mpr fun j => ?_
  rw [D.coeff_exp, pow_zero, one_pow, mul_one]
  exact D.av_coeff hv hv' j

public lemma av_p_mul_s_pow (hv' : v p < 1) {n : ℕ} (hn : n ≤ p) : v (p * D.s ^ n) ≤ 1 := by
  rw [← Real.log_nonpos_iff (v.nonneg _), map_mul,
    Real.log_mul (v.pos (Nat.cast_ne_zero.mpr hp.out.ne_zero)).ne'
      (v.pos (pow_ne_zero _ D.s_ne_zero)).ne',
    map_pow, Real.log_pow, D.log_s, neg_mul, mul_neg, ← sub_eq_add_neg,
    mul_left_comm (n : ℝ), ← mul_one_sub]
  refine mul_nonpos_of_nonpos_of_nonneg (Real.log_nonpos (v.nonneg _) hv'.le) ?_
  have hp0 : 0 < (p : ℝ) := by exact_mod_cast hp.out.pos
  rw [sub_nonneg, ← mul_div_assoc, div_le_one (sq_pos_of_pos hp0), sq]
  exact mul_le_mul (by exact_mod_cast hn) (by linarith)
    (sub_nonneg.mpr (by exact_mod_cast hp.out.one_lt.le)) hp0.le

/-! ## Coefficient bound for the log-tail -/

private lemma slope (w : AbsoluteValue K ℝ) :
    (p : ℝ) ^ 2 * Real.log (w (D.pi * D.s)) =
      Real.log (w D.pi) + 2 * Real.log (w p) := by
  have hp1 : 1 < (p : ℝ) := by exact_mod_cast hp.out.one_lt
  rw [map_mul, Real.log_mul (w.pos D.pi_ne_zero).ne' (w.pos D.s_ne_zero).ne',
    D.log_pi, D.log_s]
  have hp0 := lt_trans zero_lt_one hp1
  field_simp [(sub_pos.mpr hp1).ne']
  ring

omit [CharZero K] in
private lemma log_pi_nonpos (hv' : v p < 1) : Real.log (v D.pi) ≤ 0 := by
  rw [D.log_pi]
  exact div_nonpos_of_nonpos_of_nonneg (Real.log_nonpos (v.nonneg _) hv'.le)
    (sub_nonneg.mpr (by exact_mod_cast hp.out.one_lt.le))

private lemma av_alpha (hv' : v p < 1) : v (D.pi * D.s) ≤ 1 := by
  have hp0 : 0 < (p : ℝ) := by exact_mod_cast hp.out.pos
  rw [← Real.log_nonpos_iff (v.nonneg _),
    ← mul_le_mul_iff_right₀ (sq_pos_of_pos hp0), slope]
  linarith only [log_pi_nonpos D hv', Real.log_nonpos (v.nonneg _) hv'.le]

private lemma slope_large (hv' : v p < 1) (j : ℕ) (hj : 2 ≤ j) :
    (p : ℝ) ^ j * Real.log (v (D.pi * D.s)) ≤
      Real.log (v D.pi) + j * Real.log (v p) := by
  have hp2 : 2 ≤ (p : ℝ) := by exact_mod_cast hp.out.two_le
  induction j, hj using Nat.le_induction with
  | base => rw [slope, Nat.cast_ofNat]
  | succ j hj ih =>
    rw [pow_succ', mul_assoc]
    refine (mul_le_mul_of_nonneg_left ih (Nat.cast_nonneg _)).trans ?_
    rw [mul_add, ← mul_assoc (p : ℝ) j]
    refine add_le_add ?_ (mul_le_mul_of_nonpos_right ?_ (Real.log_nonpos (v.nonneg _) hv'.le))
    · exact (mul_le_mul_of_nonpos_right (by linarith : 1 ≤ (p : ℝ))
        (log_pi_nonpos D hv')).trans_eq (one_mul _)
    · have hj' : 2 ≤ (j : ℝ) := by exact_mod_cast hj
      rw [Nat.cast_succ]
      linarith [mul_le_mul_of_nonneg_right hp2 (Nat.cast_nonneg j)]

private lemma av_term (hv' : v p < 1) (j : ℕ) (hj : 2 ≤ j) :
    v (D.pi⁻¹ * ((D.pi * D.s) ^ (p ^ j) * ((p : K) ^ j)⁻¹)) ≤ 1 := by
  have h1 := pow_ne_zero j (Nat.cast_ne_zero (R := K) |>.mpr hp.out.ne_zero)
  have h2 := pow_ne_zero (p ^ j) (mul_ne_zero D.pi_ne_zero D.s_ne_zero)
  rw [← Real.log_nonpos_iff (v.nonneg _), map_mul,
    Real.log_mul (v.pos (inv_ne_zero D.pi_ne_zero)).ne'
      (v.pos (mul_ne_zero h2 (inv_ne_zero h1))).ne',
    map_mul, Real.log_mul (v.pos h2).ne' (v.pos (inv_ne_zero h1)).ne',
    map_inv₀, map_inv₀, map_pow, map_pow, Real.log_inv, Real.log_inv,
    Real.log_pow, Real.log_pow, Nat.cast_pow]
  linarith only [slope_large D hv' j hj]

/-! ## Splitting function -/

private def principal : PowerSeries K :=
  (D.pi * D.s) • X - (D.pi * D.s ^ p) • X ^ p

/-- Negative tail, divided by π. -/
private def tail : PowerSeries K :=
  D.pi⁻¹ • (principal D - rescale (D.pi * D.s) (ArtinHasse.logSeries K p))

private lemma coeff_p :
    (D.pi * D.s) ^ p * (p : K)⁻¹ = -(D.pi * D.s ^ p) := by
  have h : D.pi ^ p = -p * D.pi := by
    rw [← D.pi_spec, ← pow_succ, Nat.sub_add_cancel hp.out.one_lt.le]
  rw [mul_pow, h, ← div_eq_mul_inv, div_eq_iff (Nat.cast_ne_zero.mpr hp.out.ne_zero)]
  ring

private lemma tail_integral (hv' : v p < 1) : IntegralSeries v (tail D) := by
  refine IntegralSeries.univariate.mpr fun n => ?_
  simp only [tail, principal, map_smul, map_sub, coeff_X, coeff_X_pow, smul_eq_mul,
    coeff_rescale, ArtinHasse.coeff_logSeries]
  by_cases hn : n = 1
  · subst n
    rw [ite_eq_left rfl, ite_eq_right hp.out.one_lt.ne, ite_eq_left ⟨0, (pow_zero _).symm⟩]
    simp
  by_cases hp' : n = p
  · rw [ite_eq_right hn, ite_eq_left hp', ite_eq_left ⟨1, hp'.trans (pow_one _).symm⟩,
      hp', coeff_p]
    simp
  rw [ite_eq_right hn, ite_eq_right hp', mul_zero, mul_zero, sub_zero, zero_sub, mul_neg, v.map_neg]
  split
  · next h =>
      obtain ⟨j, rfl⟩ := h
      rw [Nat.cast_pow]
      apply av_term D hv'
      match j with
      | 0 => exact (hn (pow_zero _)).elim
      | 1 => exact (hp' (pow_one _)).elim
      | _+2 => omega
  · simp

omit [CharZero K] [Fact p.Prime] in
private lemma coeff_zero_log :
    constantCoeff (rescale (D.pi * D.s) (ArtinHasse.logSeries K p)) = 0 := by
  rw [← coeff_zero_eq_constantCoeff_apply, coeff_rescale, coeff_zero_eq_constantCoeff_apply,
    ArtinHasse.constantCoeff_logSeries, mul_zero]

omit [CharZero K] in
private lemma hasSubst_tail : HasSubst (tail D) := by
  apply HasSubst.of_constantCoeff_zero'
  simp [tail, principal, PowerSeries.smul_eq_C_mul, coeff_zero_log, hp.out.ne_zero]

/-- Splitting function at the chosen slope. -/
public lemma dwork_integral (hv : IsNonarchimedean v) (hv' : v p < 1) :
    IntegralSeries v (subst ((D.pi * D.s) • (X : PowerSeries K)
      - (D.pi * D.s ^ p) • X ^ p) (PowerSeries.exp K)) := by
  have h : principal D = rescale (D.pi * D.s) (ArtinHasse.logSeries K p) + D.pi • tail D := by
    rw [tail, smul_smul, mul_inv_cancel₀ D.pi_ne_zero, one_smul, add_sub_cancel]
  change IntegralSeries v (subst (principal D) _)
  rw [h, subst_exp_add (.of_constantCoeff_zero' (coeff_zero_log D))
    ((hasSubst_tail D).smul' D.pi)]
  apply IntegralSeries.mul hv
  · have he : subst (rescale (D.pi * D.s) (ArtinHasse.logSeries K p)) (PowerSeries.exp K) =
        rescale (D.pi * D.s) (ArtinHasse.series K p) := by
      rw [rescale_eq_subst, rescale_eq_subst, ArtinHasse.series,
        subst_comp_subst_apply (ArtinHasse.hasSubst_logSeries _) (.smul_X' _)]
    rw [he]
    refine IntegralSeries.univariate.mpr fun n => ?_
    rw [coeff_rescale, map_mul, map_pow]
    exact (mul_le_of_le_one_left (v.nonneg _) (pow_le_one₀ (v.nonneg _) (av_alpha D hv'))).trans
      (ArtinHasse.integral hv hv' _)
  · rw [← subst_rescale _ (hasSubst_tail D)]
    have e := D.integral_exp_zero hv hv'
    rw [exp, pow_zero, mul_one] at e
    exact (tail_integral D hv').subst hv (hasSubst_tail D) e

end OAI.NumberTheory.ExtendedRiemannHypothesis.LocalData
