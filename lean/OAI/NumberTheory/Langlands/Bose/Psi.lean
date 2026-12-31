module

public import Mathlib.Analysis.SpecialFunctions.Log.Basic

/-! # Bose segFee gain formula -/

noncomputable section
namespace OAI.NumberTheory.Langlands.Bose

open Filter Topology Real

/-- Cost at gap `d≥0` with fee difference `c>0`. -/
@[expose] public def segFee (d c : ℝ) : ℝ := d * (-log (1 - exp (-c/d)))

/-- Cost, optionally truncated to exponents < q. The case q=0 means untruncated. -/
@[expose] public def psi (q : ℕ) (d c : ℝ) : ℝ :=
  if q = 0 then segFee d c else segFee d c - segFee d (q*c)

@[simp] public theorem psi_null (d c) : psi 0 d c = segFee d c := rfl

@[simp] public theorem segFee_zero (c) : segFee 0 c = 0 := zero_mul _
@[simp] public theorem psi_zero (q c) : psi q 0 c = 0 := by simp [psi]

variable {d c : ℝ}

public theorem exp_fee_lt (hd : 0 < d) (hc : 0 < c) : exp (-c/d) < 1 := by
  rw [exp_lt_one_iff, neg_div, neg_lt_zero]; positivity

public theorem segFee_nonneg (hd : 0 ≤ d) (hc : 0 < c) : 0 ≤ segFee d c := by
  rcases hd.eq_or_lt with rfl|hd'
  · simp
  refine mul_nonneg hd (neg_nonneg.mpr (log_nonpos (sub_nonneg.mpr
    (exp_fee_lt hd' hc).le) ?_))
  exact sub_le_self _ (exp_pos _).le

public theorem segFee_anti (hd : 0 ≤ d) (hc : 0 < c) {c'} (h : c ≤ c') :
    segFee d c' ≤ segFee d c := by
  rcases hd.eq_or_lt with rfl|hd'
  · simp
  refine mul_le_mul_of_nonneg_left (neg_le_neg (log_le_log (sub_pos.mpr
    (exp_fee_lt hd' hc)) ?_)) hd
  exact sub_le_sub le_rfl (exp_le_exp.mpr
    (div_le_div_of_nonneg_right (neg_le_neg h) hd))

public theorem psi_nonneg (q) (hd : 0 ≤ d) (hc : 0 < c) : 0 ≤ psi q d c := by
  unfold psi
  split_ifs with h
  · exact segFee_nonneg hd hc
  · have : (1:ℝ) ≤ q := by exact_mod_cast Nat.one_le_iff_ne_zero.mpr h
    exact sub_nonneg.mpr (segFee_anti hd hc (le_mul_of_one_le_left hc.le this))

public theorem segFee_mul {r : ℝ} (hr : 0 ≤ r) (d c) :
    segFee (r*d) (r*c) = r * segFee d c := by
  rcases hr.eq_or_lt with rfl|hr'
  · simp
  rw [segFee, segFee, ← mul_neg, mul_div_mul_left _ _ hr'.ne', mul_assoc]

public theorem psi_mul {r : ℝ} (hr : 0 ≤ r) (q d c) :
    psi q (r*d) (r*c) = r * psi q d c := by
  unfold psi
  rw [mul_left_comm (q:ℝ), segFee_mul hr, segFee_mul hr]
  split_ifs
  · rfl
  · rw [mul_sub]

public theorem segFee_tendsto (hd : 0 ≤ d) : Tendsto (segFee d) atTop (𝓝 0) := by
  rcases hd.eq_or_lt with rfl|hd'
  · simpa only [show segFee 0 = fun _ => 0 from funext segFee_zero] using
      (tendsto_const_nhds (x := (0:ℝ)) (f := atTop (α := ℝ)))
  have h : Tendsto (fun c => exp (-c/d)) atTop (𝓝 0) :=
    tendsto_exp_atBot.comp (tendsto_neg_atTop_atBot.atBot_div_const hd')
  unfold segFee
  simpa only [sub_zero, log_one, neg_zero, mul_zero] using (((tendsto_const_nhds (x := (1:ℝ))).sub h).log
    (by norm_num)).neg.const_mul d

public theorem psi_tendsto (q) (hd : 0 ≤ d) : Tendsto (psi q d) atTop (𝓝 0) := by
  by_cases h : q = 0
  · subst q; exact segFee_tendsto hd
  unfold psi
  simp only [ite_eq_right h]
  simpa using (segFee_tendsto hd).sub ((segFee_tendsto hd).comp
    (tendsto_id.const_mul_atTop (by positivity : (0:ℝ) < q)))

end OAI.NumberTheory.Langlands.Bose
