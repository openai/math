module

public import OAI.NumberTheory.BirchSwinnertonDyer.BSD.P3.Stable.Wave.Kernel
import Mathlib.Analysis.Complex.ExponentialBounds


@[expose] public noncomputable section

namespace OAI.NumberTheory.BirchSwinnertonDyer.BSD.P3.Stable.Wave
open Filter Real
open scoped ContDiff Topology

variable {t y : ℝ}

/-- Undamped moments: leading term one. -/
def N (k : ℕ) (y : ℝ) := exp y * S k y

def B (y : ℝ) := 4*y^2 * N 3 y - 16*y * N 2 y + 9 * N 1 y

lemma sumN (k : ℕ) (hy : 0 < y) :
    HasSum (fun j => m j ^ k * exp (-((m j - 1)*y))) (N k y) :=
  ((sumS _ hy).mul_left _).congr_fun fun _ => by rw [mul_left_comm, ← exp_add]; ring_nf

private lemma tail (k : ℕ) (hy : 0 < y) :
    HasSum (fun j => m (j+1) ^ k * exp (-((m (j+1) - 1)*y))) (N k y - 1) := by
  simpa [m] using (hasSum_nat_add_iff' 1).mpr (sumN k hy)

lemma N_lower (k : ℕ) (hy : 0 < y) : 1 ≤ N k y :=
  sub_nonneg.mp (by rw [← (tail k hy).tsum_eq]; exact tsum_nonneg fun j => by unfold m; positivity)

private lemma gaps (hy : 0 < y) :
    N 2 y ≤ N 3 y ∧ N 2 y - N 1 y ≤ N 3 y - N 2 y := by
  refine ⟨hasSum_le (fun j => ?_) (sumN _ hy) (sumN _ hy),
    hasSum_le (fun j => ?_) ((sumN _ hy).sub (sumN _ hy)) ((sumN _ hy).sub (sumN _ hy))⟩
  · exact mul_le_mul_of_nonneg_right (pow_le_pow_right₀ (one_le_m _) (by decide)) (exp_pos _).le
  · rw [← sub_mul, ← sub_mul]
    have : 0 ≤ m j := zero_le_one.trans (one_le_m j)
    refine mul_le_mul_of_nonneg_right ?_ (exp_pos _).le
    linear_combination mul_nonneg this (sq_nonneg (m j - 1))

/-! ## Numerical bound for the tail -/

private def a (j : ℕ) := 36 * m j ^ 4 * exp (-((m j - 1)*3))

private lemma e3 : 20 < exp 3 := by
  rw [show (3:ℝ) = (3:ℕ) * (1:ℝ) by norm_num, exp_nat_mul]
  refine lt_of_lt_of_le ?_ (pow_le_pow_left₀ (by norm_num) exp_one_gt_d9.le _)
  norm_num

private lemma ratio (j : ℕ) (hj : 1 ≤ j) : a (j+1) < a j * 0.01 := by
  have hj' : (1:ℝ) ≤ j := by exact_mod_cast hj
  have h₁ : m (j+1) ≤ 3 * m j := by unfold m; push_cast; nlinarith
  have h₂ : m j + 5 ≤ m (j+1) := by unfold m; push_cast; nlinarith
  have h : 3^4 * exp (-15) < 0.01 := by
    rw [exp_neg, ← div_eq_mul_inv, div_lt_iff₀ (exp_pos _),
      show (15:ℝ) = (5:ℕ) * (3:ℝ) by norm_num, exp_nat_mul]
    linarith [pow_le_pow_left₀ (by norm_num) e3.le 5]
  have mp (i) : 0 < m i := lt_of_lt_of_le one_pos (one_le_m _)
  calc
    a (j+1) ≤ 36 * (3 * m j)^4 * exp (-((m j - 1)*3) + -15) := by
      have := mp j; have := mp (j+1)
      unfold a; gcongr; linarith
    _ = a j * (3^4 * exp (-15)) := by rw [a, exp_add]; ring
    _ < _ := mul_lt_mul_of_pos_left h (by unfold a m; positivity)

private lemma head : a 1 < 1.2 := by
  norm_num [a, m]
  rw [exp_neg, ← div_eq_mul_inv, div_lt_iff₀ (exp_pos _),
    show (9:ℝ) = (3:ℕ) * (3:ℝ) by norm_num, exp_nat_mul]
  linarith [pow_le_pow_left₀ (by norm_num) e3.le 3]

private lemma tail_small (hy : 3 ≤ y) : 4*y^2 * (N 4 y - 1) < 2 := by
  have ha (j : ℕ) : a (j+1) ≤ 1.2 * 0.01 ^ j := by
    induction j with
    | zero => simpa using head.le
    | succ j ih =>
      rw [pow_succ, ← mul_assoc]
      exact (ratio _ (by omega)).le.trans (mul_le_mul_of_nonneg_right ih (by norm_num))
  have hy' : 0 < y := by linarith
  refine lt_of_le_of_lt (hasSum_le (fun j => le_trans ?_ (ha j))
    ((tail 4 hy').mul_left _) ((hasSum_geometric_of_lt_one (by norm_num)
      (by norm_num : (0.01:ℝ) < 1)).mul_left _)) (by norm_num)
  have h : y ≤ 3 * exp (y - 3) := by linarith [add_one_le_exp (y - 3)]
  have hm : 4 ≤ m (j+1) := by
    unfold m; push_cast; nlinarith [(j.cast_nonneg (α := ℝ))]
  calc
    _ ≤ 4 * (3 * exp (y - 3))^2 * (m (j+1)^4 * exp (-((m (j+1) - 1)*y))) := by gcongr
    _ = 36 * m (j+1)^4 * exp ((y-3)+(y-3) + -((m (j+1) - 1)*y)) := by
      rw [exp_add, exp_add]; ring
    _ ≤ a _ := by unfold a; gcongr; nlinarith

/-! ## Negative half via B -/

private lemma dN (k : ℕ) (hy : 0 < y) : HasDerivAt (N k) (N k y - N (k+1) y) y := by
  convert! (hasDerivAt_exp y).mul (dS k hy) using 1
  unfold N; ring

private lemma dB (hy : 0 < y) :
    HasDerivAt B (8*y * N 3 y - 16 * N 2 y + 16*y * (N 3 y - N 2 y)
      - 9 * (N 2 y - N 1 y) - 4*y^2 * (N 4 y - N 3 y)) y := by
  convert! (((((hasDerivAt_id' y).pow 2).const_mul 4).mul (dN 3 hy)).sub
    (((hasDerivAt_id' y).const_mul 16).mul (dN 2 hy))).add ((dN 1 hy).const_mul 9) using 1
  norm_num
  ring

lemma lower_deriv_B (hy : 3 ≤ y) : 6 < deriv B y := by
  have hy' : 0 < y := by linarith
  obtain ⟨ha, hb⟩ := gaps hy'
  have hn := N_lower 3 hy'
  rw [(dB hy').deriv]
  linear_combination
    tail_small hy + (8 + 4*y^2) * hn + 8 * N 3 y * hy +
      (16*y + 7)*ha + 9 * hb

lemma mono_B : StrictMonoOn B (Set.Ici 3) :=
  strictMonoOn_of_deriv_pos (convex_Ici _)
    (fun _ hx => (dB (lt_of_lt_of_le (by norm_num) hx)).continuousAt.continuousWithinAt)
    (fun _ hx => (by norm_num : (0:ℝ) < 6).trans (lower_deriv_B (interior_subset hx)))

lemma lower_B (hy : 5 ≤ y) : 0 < B y := by
  have hy' : 0 < y := by linarith
  have h₁ := N_lower 1 hy'
  have h₃ := N_lower 3 hy'
  unfold B
  have h : 4 ≤ y := by linarith
  linear_combination 9*h₁ + 16*y * (gaps hy').1 + 4*y * N 3 y * h

private def Q (y : ℝ) := 4*y^2 * N 3 y - 14*y * N 2 y + 6 * N 1 y

private lemma Q_pos (hy : 3 < y) : 0 < Q y := by
  have hy' : 0 < y := by linarith
  obtain ⟨ha, hb⟩ := gaps hy'
  have h : 0 < N 3 y * (4*y^2 - 14*y + 6) :=
    mul_pos (one_pos.trans_le (N_lower 3 hy')) (by nlinarith)
  have : 0 ≤ 14*y - 12 := by linarith
  unfold Q
  linear_combination h + (14*y - 12) * ha + 6*hb

private lemma d (t : ℝ) :
    deriv g t * exp (Y t) = -(2 * Y t * Q (Y t)) := by
  have h := ((((dY t).pow 2).const_mul 4).mul
    ((dS 2 (Y_pos t)).comp t (dY t))).sub
    (((dY t).const_mul 6).mul ((dS 1 (Y_pos t)).comp t (dY t)))
  change HasDerivAt g _ _ at h
  rw [h.deriv]
  norm_num [Q, N]
  ring

lemma fall (ht : 0 ≤ t) : deriv g t < 0 := by
  have h := Q_pos (pi_gt_three.trans_le (Y_lower ht))
  rw [← mul_lt_mul_iff_left₀ (exp_pos (Y t)), d, zero_mul, neg_lt_zero]
  have := Y_pos t
  positivity

lemma deriv_g (t : ℝ) :
    deriv g t = (2 * Y (-t) * exp (-t - Y (-t))) * B (Y (-t)) := by
  have h := (((hasDerivAt_id' t).neg).exp.mul
    ((smooth_g.differentiable (by simp) (-t)).hasDerivAt.comp t (hasDerivAt_id' t).neg))
  change HasDerivAt (fun x => exp (-x) * g (-x)) _ _ at h
  rw [← funext reflect_g] at h
  rw [h.deriv, ← mul_left_inj' (exp_pos (Y (-t))).ne']
  rw [mul_right_comm _ (B _), mul_assoc _ (exp (_ - _)), ← exp_add, sub_add_cancel]
  have e := d (-t)
  dsimp only [Function.comp_apply, B, Q, N] at *
  rw [g]
  linear_combination - exp (-t) * e

/-- The signal is unimodal. The crest is between -1 and 0. -/
lemma crest :
    ∃ a ∈ Set.Icc (-1:ℝ) 0,
      MonotoneOn g (Set.Iic a) ∧ AntitoneOn g (Set.Ici a) := by
  let b (t : ℝ) := B (Y (-t))
  have c : Continuous b := continuous_iff_continuousAt.mpr fun t =>
    (((dB (Y_pos (-t))).continuousAt.comp (dY (-t)).continuousAt).comp continuousAt_id.neg)
  have p (t : ℝ) : 0 < 2 * Y (-t) * exp (-t - Y (-t)) := by have := Y_pos (-t); positivity
  have neg : b 0 < 0 := by
    have h := fall (t := 0) le_rfl
    rw [deriv_g] at h
    exact neg_of_mul_neg_right h (p 0).le
  have pos : 0 < b (-1) := lower_B (by
    unfold Y; rw [neg_neg, mul_one]; nlinarith [pi_gt_three, add_one_le_exp 2])
  obtain ⟨a, ha, ea⟩ := intermediate_value_Icc' (by norm_num : (-1:ℝ) ≤ 0)
    c.continuousOn ⟨neg.le, pos.le⟩
  have hb : AntitoneOn b (Set.Iic 0) := fun _ hx _ hy h =>
    mono_B.monotoneOn (pi_gt_three.le.trans (Y_lower (neg_nonneg.mpr hy)))
      (pi_gt_three.le.trans (Y_lower (neg_nonneg.mpr hx)))
      (Y_strictMono.monotone (neg_le_neg h))
  have hd := smooth_g.differentiable (by simp)
  refine ⟨a, ha, monotoneOn_of_deriv_nonneg (convex_Iic _) hd.continuous.continuousOn
    hd.differentiableOn (fun t ht => ?_), antitoneOn_of_deriv_nonpos (convex_Ici _)
    hd.continuous.continuousOn hd.differentiableOn (fun t ht => ?_)⟩
  · have h : t ≤ a := show t ∈ Set.Iic a from interior_subset ht
    rw [deriv_g]
    exact mul_nonneg (p t).le (ea.ge.trans (hb (h.trans ha.2) ha.2 h))
  · rcases le_total 0 t with ht'|ht'
    · exact (fall ht').le
    · rw [deriv_g]
      exact mul_nonpos_of_nonneg_of_nonpos (p t).le ((hb ha.2 ht' (interior_subset ht)).trans ea.le)

end OAI.NumberTheory.BirchSwinnertonDyer.BSD.P3.Stable.Wave
