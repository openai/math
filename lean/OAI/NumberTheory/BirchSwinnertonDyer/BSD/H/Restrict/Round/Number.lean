module

public import OAI.NumberTheory.BirchSwinnertonDyer.BSD.H.Restrict.Game

@[expose] public noncomputable section

/-! ## Numerical allowances for moves -/

namespace OAI.NumberTheory.BirchSwinnertonDyer.BSD.H.Restrict

open Real SharedCat P2

variable {ι : Type} [Fintype ι] {r : Round ι}

namespace Round

/-- Convenient strict-discount positivity principle. -/
private lemma discount_pos {x y : ℝ} (hx : x ≤ (1000:ℝ)⁻¹) (hy : 0 ≤ y) (hy' : y < 1000) :
    0 < 1 - y*x :=
  sub_pos.mpr <| (mul_le_mul_of_nonneg_left hx hy).trans_lt <| by
    rw [← div_eq_mul_inv, div_lt_one (by norm_num : (0:ℝ) < 1000)]
    exact hy'

omit [Fintype ι] in
lemma tiny_pos (r : Round ι) : 0 < r.tiny := by
  unfold tiny
  exact exp_pos _

namespace Ready

variable (hr : r.Ready)
include hr

lemma overhead_one : 1 ≤ r.overhead := by
  rw [overhead]; exact one_le_pow₀ hr.one_le_L

lemma fee_pos : 0 < r.fee := by
  rw [fee]
  exact div_pos hr.δ_pos (mul_pos (by norm_num) (zero_lt_one.trans_le hr.overhead_one))

lemma fee_overhead : r.fee * r.overhead ≤ r.ε / 1000 := by
  rw [fee, div_mul_eq_mul_div, mul_div_mul_right _ _ (zero_lt_one.trans_le hr.overhead_one).ne']
  exact div_le_div_of_nonneg_right hr.δ_le (by norm_num)

lemma fee_small : r.fee ≤ r.ε / 1000 :=
  (le_mul_of_one_le_right hr.fee_pos.le hr.overhead_one).trans hr.fee_overhead

lemma fee_le : r.fee ≤ r.ε :=
  hr.fee_small.trans (div_le_self r.ε_pos.le (by norm_num))

lemma ε_small : r.ε ≤ (1000:ℝ)⁻¹ := by
  have hD : (1:ℝ) ≤ r.D := by exact_mod_cast hr.D_lo
  have := r.ε_pos
  linear_combination hr.depth/1000 + r.ε * hD

lemma ε4 : 0 < 1 - 4 * r.ε :=
  discount_pos hr.ε_small (by norm_num) (by norm_num)

lemma ε5 : 0 < 1 - 5 * r.ε :=
  discount_pos hr.ε_small (by norm_num) (by norm_num)

lemma less_fee : 0 < 1 - r.fee := sub_pos.mpr (hr.fee_le.trans_lt r.ε_lt)

lemma tol_pos : 0 < r.tol := by
  rw [tol]
  exact one_div_pos.mpr <| pow_pos hr.N_pos _

lemma thousand_L : 1000 ≤ r.L := by
  apply le_trans _ hr.k_L
  have h := hr.ε_small
  rw [ε, ← one_div, one_div_le_one_div (by exact_mod_cast r.k_pos : (0:ℝ) < r.k)
    (by norm_num : (0:ℝ) < 1000)] at h
  exact h

lemma L_N' : r.L ≤ (r.N:ℝ) := (le_self_pow₀ hr.one_le_L (by decide)).trans hr.L_N

lemma thousand_N : 1000 ≤ (r.N:ℝ) := hr.thousand_L.trans hr.L_N'

lemma fee_n : 1000*r.L/(r.N:ℝ) ≤ r.fee := by
  round_pos hr.toOk
  have := hr.fee_pos
  have a := hr.asym
  have b := hr.L_N
  have c := hr.thousand_L
  have d := hr.one_le_L
  powerlog a b c d ⊢
  linear_combination a/2 + 3*b/4 + c + 73*d

lemma one_div_fee : 1/(r.N:ℝ) ≤ r.fee := by
  refine (div_le_div_of_nonneg_right ?_ hr.N_pos.le).trans hr.fee_n
  exact one_le_mul_of_one_le_of_one_le (by norm_num) hr.one_le_L

lemma tol_mul_N : (r.N:ℝ) * r.tol = 1 / r.N := by
  rw [tol, sq, ← div_div, mul_div_cancel₀ _ hr.N_pos.ne']

lemma tol_fee : r.tol ≤ r.fee :=
  (le_mul_of_one_le_left hr.tol_pos.le hr.one_le_N).trans
    (hr.tol_mul_N.le.trans hr.one_div_fee)

variable (s : Stage r)

lemma N_T : (r.N:ℝ) ≤ s.T :=
  (le_self_pow₀ hr.one_le_N (by decide)).trans (hr.T_ten s)

lemma thousand_T : 1000 ≤ s.T := hr.thousand_N.trans (hr.N_T s)

lemma fee_T : 1 ≤ s.T * r.fee := by
  refine le_trans ?_ (mul_le_mul_of_nonneg_right (hr.N_T s) hr.fee_pos.le)
  rw [mul_comm]
  exact (div_le_iff₀ hr.N_pos).mp hr.one_div_fee

lemma K_cube (i) : s.K i ≤ s.T^3 := by
  rw [hr.K_eq]
  stage_pos hr.toOk s
  have := hr.v_pos s i
  have b := hr.v_min s i
  have c := hr.T_ten s
  have d := hr.D_up
  have e := hr.L_N'
  have f := hr.one_le_N
  have h2 : (1:ℝ) ≤ 2 := by norm_num
  powerlog b c d e f h2 ⊢
  linear_combination b + c + d + 3*e + 2*f + h2

lemma T_sq_fee (i) : s.T^2 ≤ s.K i * r.fee := by
  rw [hr.K_eq]
  stage_pos hr.toOk s
  have := hr.v_pos s i
  have := hr.fee_pos
  have a := hr.fee_n
  have b := hr.v_max s i
  have c : (2:ℝ) ≤ r.D + 2 := le_add_of_nonneg_left (by positivity)
  have d : (1:ℝ) ≤ 1000 := by norm_num
  powerlog a b c d ⊢
  linear_combination a + b + c + d

lemma tax_lo : s.T^7 ≤ r.fee*s.T^8 := by
  rw [pow_succ _ 7, mul_left_comm, mul_comm r.fee]
  exact le_mul_of_one_le_right (pow_nonneg (hr.T_pos s).le _) (hr.fee_T s)

lemma tax_one : 1 ≤ r.fee*s.T^8 :=
  (one_le_pow₀ (hr.T_one s)).trans (hr.tax_lo s)

lemma tax_qty (i) {n : ℕ} (hn : (n:ℝ) ≤ s.T) : 4 * s.K i * n ≤ r.fee * s.T^8 := calc
  _ ≤ s.T^2 * s.T^3 * s.T^2 := by
    have := hr.K_pos s i
    have h4 : (4:ℝ) ≤ s.T := le_trans (by norm_num) (hr.thousand_T s)
    gcongr
    · exact h4.trans (le_self_pow₀ (hr.T_one s) (by decide))
    · exact hr.K_cube s i
    · exact hn.trans (le_self_pow₀ (hr.T_one s) (by decide))
  _ = s.T^7 := by ring
  _ ≤ _ := hr.tax_lo s

lemma tax_N : 10 * r.N ≤ r.fee * s.T^8 := calc
  _ ≤ s.T * s.T := mul_le_mul (le_trans (by norm_num) (hr.thousand_T s)) (hr.N_T s)
      hr.N_pos.le (hr.T_pos s).le
  _ ≤ _ := by rw [← sq]; exact (pow_le_pow_right₀ (hr.T_one s) (by decide)).trans (hr.tax_lo s)

lemma v_one (i) : s.v i ≤ 1 :=
  (hr.v_le s i).trans (pow_le_one₀ r.ε_pos.le r.ε_lt.le)

/-! ### Rates for raising levels -/

lemma K_raise (i) (j k) :
    s.K i * s.v i * (s.threshold k - s.raised j) =
      k - j - r.δ^2 := by

  unfold Stage.K Stage.threshold Stage.raised Stage.cut
  stage_pos hr.toOk s
  have := hr.v_pos s i
  field_simp
  ring

lemma raised_lt {j k} (h : r.ε ≤ k - j) : s.raised j < s.threshold k := by
  rw [← sub_pos,
      ← mul_pos_iff_of_pos_left (mul_pos (hr.K_pos s ⊥) (hr.v_pos s ⊥)), hr.K_raise]
  rw [sq]
  exact sub_pos.mpr <| (mul_lt_of_lt_one_right hr.δ_pos (hr.δ_le.trans_lt r.ε_lt)).trans_le
    (hr.δ_le.trans h)

lemma rebate_raise (i) {j k} (h : r.ε ≤ k - j) :
    (1-5*r.ε) * (k - j) ≤
      s.K i * ((1-4*r.ε) * s.v i) * (s.threshold k - s.raised j) := by
  rw [mul_left_comm (s.K i), mul_assoc, hr.K_raise]
  have hsq : r.δ^2 ≤ r.ε * (k - j) := by
    rw [sq]; exact mul_le_mul hr.δ_le (hr.δ_le.trans h) hr.δ_pos.le r.ε_pos.le
  linear_combination hsq + 4*r.δ^2 * r.ε_pos.le

lemma fee_raise (i) {j k} (h : k - j ≤ s.T^2) : s.v i * (s.threshold k - s.raised j) ≤ 1 := by
  rw [← mul_le_mul_iff_right₀ (hr.K_pos s i), ← mul_assoc, hr.K_raise, mul_one]
  apply (sub_le_self _ (sq_nonneg _)).trans
  exact h.trans (hr.K_ge_sq s i)

lemma window_T : log r.L ≤ s.T :=
  (log_le_self hr.L_pos.le).trans (hr.L_N'.trans (hr.N_T s))

lemma threshold_mono : StrictMono s.threshold := by
  intro _ _ h
  unfold Stage.threshold Stage.cut
  stage_pos hr.toOk s
  gcongr

lemma log_q : log s.q = -(s.T^2)/2 - log s.T := by
  rw [Stage.q, log_div (exp_pos _).ne' (hr.T_pos s).ne', log_exp,neg_div]

lemma τ_pos : 0 < s.τ := by rw [Stage.τ]; exact div_pos (hr.q_pos s) (pow_pos (hr.T_pos s) _)

lemma log_tiny : log r.tiny = -(s.T^3) := by
  rw [tiny, Primary.Showcase.tiny, show Primary.dimAxes ι = r.D from rfl, log_exp, hr.T_eq,
    show 300*r.D = (100*r.D)*3 by omega, pow_mul]

lemma tiny_τ : r.tiny ≤ s.τ := by
  rw [← log_le_log_iff r.tiny_pos (hr.τ_pos s), hr.log_tiny s, Stage.τ,
    log_div (hr.q_pos s).ne' (pow_pos (hr.T_pos s) _).ne', hr.log_q, log_pow]
  have a := mul_le_mul_of_nonneg_right (hr.thousand_T s) (sq_nonneg s.T)
  have b := le_self_pow₀ (hr.T_one s) (by decide : 2 ≠ 0)
  push_cast
  linarith only [a,b, log_le_sub_one_of_pos (hr.T_pos s), hr.T_one s]

lemma tax_τ : s.T^8 * s.τ ≤ s.q * r.L := by
  rw [Stage.τ,mul_comm, div_mul_eq_mul_div,
    div_le_iff₀ (pow_pos (hr.T_pos s) _), mul_assoc]
  apply mul_le_mul_of_nonneg_left _ (hr.q_pos s).le
  exact (pow_le_pow_right₀ (hr.T_one s) (by decide : 8 ≤ 100)).trans
    (le_mul_of_one_le_left (pow_nonneg (hr.T_pos s).le _) hr.one_le_L)

end Ready
end Round
end OAI.NumberTheory.BirchSwinnertonDyer.BSD.H.Restrict
