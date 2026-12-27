module
public import OAI.NumberTheory.BirchSwinnertonDyer.BSD.P6.LocalEps.Perf
public import OAI.NumberTheory.BirchSwinnertonDyer.BSD.P6.LocalEps.Ell

@[expose] public section
noncomputable section

namespace OAI.NumberTheory.BirchSwinnertonDyer.BSD.P6.LocalEps

open Common.Hodge

variable {p : Nat.Primes}


open B Common Filter

variable (p : Nat.Primes)
  {R : Type} [NormedCommRing R] [IsUltrametricDist R]
    [NormedAlgebra ℚ_[p] R] [NormOneClass R]

lemma norm_frob_err (w : R) (hw : ‖w‖ ≤ 1) :
    ‖(1+w)^p.val - 1 - w^p.val‖ ≤ (p.val:ℝ)⁻¹ * ‖w‖ := by
  rw [add_pow_prime_eq p.2, one_pow, add_assoc, add_sub_cancel_left, add_sub_cancel_left,
      mul_one, ← map_natCast (algebraMap ℚ_[p] R), ← Algebra.smul_def]
  refine (norm_mul_le ..).trans ?_
  rw [norm_smul, Padic.norm_p]
  refine mul_le_of_le_one_right (by positivity)
    (IsUltrametricDist.norm_sum_le_of_forall_le_of_nonneg zero_le_one ?_)
  intro k _
  rw [one_pow, one_mul]
  refine (norm_mul_le ..).trans ((mul_le_of_le_one_left (norm_nonneg _) ?_).trans
    (IsUltrametricDist.norm_natCast_le_one ..))
  exact (norm_pow_le ..).trans (pow_le_one₀ (norm_nonneg _) hw)

private lemma p1 : (1:ℝ) < p.val := by exact_mod_cast p.2.one_lt

private lemma rad_zero : radX p Band.d 0 < 1/2 := by
  have hp := p1 p
  have : 1 < depth p := by rw [depth, lt_div_iff₀ (by linarith)]; linarith
  simp only [radX, valX, pow_zero, div_one, Band.d]
  rw [Real.rpow_neg (by positivity), one_div, inv_lt_inv₀ (by positivity) (by positivity)]
  rcases p.2.two_le.eq_or_lt with he | he
  · have : 1 < 7/8 * depth p := by rw [depth,←he]; norm_num
    have := Real.rpow_lt_rpow_of_exponent_lt hp this
    simpa [← he] using this
  · have hp3 : (3:ℝ) ≤ p.val := by exact_mod_cast he
    calc
      _ < (3:ℝ) ^ (7/8:ℝ) := by
        refine lt_of_pow_lt_pow_left₀ 8 (by positivity) ?_
        rw [← Real.rpow_mul_natCast (by norm_num)]
        norm_num
      _ ≤ (p.val:ℝ) ^ (7/8:ℝ) := Real.rpow_le_rpow (by positivity) hp3 (by positivity)
      _ ≤ _ := Real.rpow_le_rpow_of_exponent_le hp.le (by linarith)

private lemma rad_step (n) :
    radX p Band.d (n+1)^p.val = radX p Band.d n ∧
      (p.val:ℝ)⁻¹ * radX p Band.d (n+1) < radX p Band.d n := by
  simp only [radX, valX, pow_succ, depth, Band.d]
  have hp := p1 p
  have hm := sub_pos.mpr hp
  constructor
  · rw [← Real.rpow_mul_natCast (by positivity)]
    congr 1; field_simp
  · rw [← Real.rpow_neg_one, ← Real.rpow_add (by linarith)]
    apply Real.rpow_lt_rpow_of_exponent_lt hp
    field_simp
    nlinarith [one_le_pow₀ hp.le (n:=n)]

lemma ulog_radX [NormMulClass R] [CompleteSpace R] {n} {w : R}
    (hw : ‖w‖ = radX p Band.d n) :
    ‖ulog p (1+w)‖ = (p.val:ℝ)^n * radX p Band.d 0 := by
  induction n generalizing w with
  | zero =>
    rw [ulog_norm p (by simpa [hw] using rad_zero p), add_sub_cancel_left, hw, pow_zero, one_mul]
  | succ n ih =>
    have hp := p1 p
    have hw' : ‖w‖ < 1 := by
      rw [hw, radX, valX, depth, Band.d]
      have := sub_pos.mpr hp
      exact Real.rpow_lt_one_of_one_lt_of_neg hp (neg_neg_of_pos (by dsimp; positivity))
    have hn : ‖w^p.val‖ = radX p Band.d n := by rw [norm_pow, hw]; exact (rad_step p n).1
    have hr : ‖(1+w)^p.val - 1 - w^p.val‖ < ‖w^p.val‖ := (norm_frob_err p w hw'.le).trans_lt
      (by rw [hw,hn]; exact (rad_step p n).2)
    have ht := IsUltrametricDist.norm_add_eq_max_of_norm_ne_norm hr.ne
    rw [max_eq_right hr.le, sub_add_cancel, hn] at ht
    have h := ih ht
    rw [add_sub_cancel, ulog_pow p (isLogUnit_of_near (by simpa)),
        ← Nat.cast_smul_eq_nsmul ℚ_[p], norm_smul, Padic.norm_p,
        inv_mul_eq_iff_eq_mul₀ (by positivity), ← mul_assoc, ← pow_succ'] at h
    exact h

lemma ell_radX [NormMulClass R] [CompleteSpace R] {n} {w : R}
    (hw : ‖w‖ = radX p Band.d n) :
    ‖ell p w‖ = (q p:ℝ) * ((p.val:ℝ)^n * radX p Band.d 0) := by
  rw [ell, norm_smul, norm_inv, norm_gammaLog, inv_inv, ulog_radX p hw]

lemma large_ell :
    ∀ᶠ n in atTop, ∀ (R : Type) [NormedField R] [NormedAlgebra ℚ_[p] R]
      [IsUltrametricDist R] [CompleteSpace R] (w : R),
      ‖w‖ = radX p Band.d n → 1 < ‖ell p w‖ := by
  have hp := p1 p
  have : 0 < q p := by linarith [q_ge p]
  filter_upwards [((tendsto_pow_atTop_atTop_of_one_lt hp).atTop_mul_const
    (show 0 < radX p Band.d 0 by unfold radX; positivity)).const_mul_atTop
    (show 0 < (q p:ℝ) by positivity) (eventually_gt_atTop 1)] with n hn K _ _ _ _ w hw
  rw [ell_radX p hw]
  exact hn

end OAI.NumberTheory.BirchSwinnertonDyer.BSD.P6.LocalEps
