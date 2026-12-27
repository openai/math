module
public import OAI.NumberTheory.BirchSwinnertonDyer.BSD.P2.Primary.Prepare.Agenda
import Mathlib.Analysis.SpecialFunctions.Pow.Asymptotics

/-!
# Scale inequalities

Pick the low root-order power small compared to the price polynomial
exponent d. Save a still smaller power in relative error.
-/

@[expose] public noncomputable section

namespace OAI.NumberTheory.BirchSwinnertonDyer.BSD.P2.Primary.Prepare
open Finset Filter Real
open scoped Classical Topology

variable {ι : Type} [Fintype ι]

namespace Speed

def δ (d : ℕ) := power d / 4

def roots (d N : ℕ) := ⌈(N : ℝ) ^ power d⌉₊

def micro (d N : ℕ) := Showcase.rel N (δ d) / 16

def tau (N : ℕ) := (N : ℝ)^(-(1/4):ℝ)

variable (d : ℕ)

lemma power_pos : 0 < power d := by unfold power; positivity

lemma δ_pos : 0 < δ d := div_pos (power_pos d) (by norm_num)

lemma small : power d * ((d:ℝ)+1) = 1/8 := by unfold power; field_simp

lemma little : power d ≤ 1/8 := by
  rw [← small d]
  exact le_mul_of_one_le_right (power_pos d).le (by simp)

lemma little' : δ d ≤ 1/32 := by unfold δ; linarith only [little d]

lemma roots_pos {N} (h : 0 < N) : 0 < roots d N := by unfold roots; positivity

lemma micro_pos {N} (h : 0 < N) : 0 < micro d N := by unfold micro Showcase.rel; positivity

lemma micro_le {N} (h : 0 < N) : micro d N ≤ 1 := by
  have hn : (1:ℝ) ≤ N := by exact_mod_cast h
  exact (div_le_one (by norm_num)).mpr
    ((rpow_le_one_of_one_le_of_nonpos hn (neg_nonpos.mpr (δ_pos d).le)).trans (by norm_num))

lemma tau_spec {N} (h : 0 < N) : 0 < tau N ∧ tau N ≤ 1 ∧ 1 / √N = tau N ^ 2 := by
  have hn : (1:ℝ) ≤ N := by exact_mod_cast h
  unfold tau
  refine ⟨by positivity,rpow_le_one_of_one_le_of_nonpos hn (by norm_num),?_⟩
  rw [sqrt_eq_rpow,one_div, ← rpow_neg (by positivity), ← rpow_mul_natCast (by positivity)]
  norm_num

lemma roots_upper {N} (h : 0 < N) : (roots d N : ℝ) ≤ 2*(N : ℝ)^power d := by
  have hn : (1:ℝ) ≤ N := by exact_mod_cast h
  refine (Nat.ceil_lt_add_one (by positivity)).le.trans ?_
  rw [two_mul]
  gcongr
  exact one_le_rpow hn (power_pos d).le

lemma apart (x y C : ℝ) (h : x < y) :
    ∀ᶠ N : ℕ in atTop, C * (N : ℝ)^x ≤ (N : ℝ)^y := by
  filter_upwards [((tendsto_rpow_atTop (sub_pos.mpr h)).comp tendsto_natCast_atTop_atTop).eventually
    (eventually_ge_atTop C), eventually_gt_atTop 0] with N hn pos
  rwa [← le_div_iff₀ (by positivity), ← rpow_sub (by positivity)]

lemma apart_micro (x C : ℝ) (h : x < -δ d) :
    ∀ᶠ N : ℕ in atTop, C * (N : ℝ)^x ≤ micro d N / 2 := by
  filter_upwards [apart _ _ (32*C) h] with N hn
  unfold micro Showcase.rel
  linarith only [hn]

omit [Fintype ι] in
lemma enough (K : ℕ) : ∀ᶠ N in atTop, K * roots d N ≤ Showcase.qty ι N := by
  filter_upwards [apart (power d) 1 (K*2) ((little d).trans_lt (by norm_num)),
    eventually_gt_atTop 0] with N hn hp
  have lt : (K : ℝ) * roots d N ≤ N := by
    rw [rpow_one,mul_assoc] at hn
    exact le_trans (mul_le_mul_of_nonneg_left (roots_upper d hp) (by positivity)) hn
  exact (show K*roots d N ≤ N by exact_mod_cast lt).trans (Nat.le_self_pow (by omega) N)

lemma rates (C : ℝ) : ∀ᶠ N in atTop, tau N * C ≤ micro d N / 2 := by
  filter_upwards [apart_micro d (-(1/4)) C (by linarith only [little' d])] with N hn
  rwa [mul_comm]

lemma prices (K : ℕ) {C : ℝ} (hc : 0 ≤ C) :
    ∀ᶠ N in atTop, C * ((K * roots d N : ℕ) : ℝ)^d / √N ≤ micro d N / 2 := by
  have lt : power d * d - 1/2 < -δ d := by linarith only [small d,power_pos d,little' d]
  filter_upwards [apart_micro d _ (C*(K*2)^d) lt,eventually_gt_atTop 0] with N hn pos
  rw [rpow_sub (by positivity),rpow_mul_natCast (by positivity),← sqrt_eq_rpow,
    ← mul_div_assoc, mul_assoc, ← mul_pow, mul_assoc] at hn
  rw [Nat.cast_mul]
  refine le_trans ?_ hn
  gcongr
  exact roots_upper d pos

lemma night_exp : ∀ᶠ N : ℕ in atTop, exp (2 / (N:ℝ)) ≤ 1 + micro d N := by
  filter_upwards [apart_micro d (-1) 4 (by linarith only [little' d]),
    eventually_ge_atTop 4] with N hn h
  rw [rpow_neg_one, ← div_eq_mul_inv] at hn
  have ge : (4:ℝ) ≤ N := by exact_mod_cast h
  have pos : 0 < N := by omega
  have half : 2/(N:ℝ) ≤ 1/2 := (div_le_iff₀ (by positivity)).mpr (by linarith only [ge])
  have lt := half.trans_lt (show (1:ℝ)/2 < 1 by norm_num)
  refine (exp_bound_div_one_sub_of_interval (by positivity) lt).trans
    ((div_le_iff₀ (sub_pos.mpr lt)).mpr ?_)
  have div : 2/(N:ℝ) ≤ micro d N / 2 :=
    le_trans (div_le_div_of_nonneg_right (by norm_num) (by positivity)) hn
  linarith only [div,mul_le_mul_of_nonneg_left half (micro_pos d pos).le]

omit [Fintype ι] in
lemma low_weights (C : ℝ) {W : ℝ} (w : 0 < W) :
    ∀ᶠ N in atTop, C * (log (2*Showcase.qty ι N) / roots d N) ≤ micro d N * W := by
  have p : 0 < power d - δ d := by unfold δ; linarith only [power_pos d]
  have tends : Tendsto (fun x : ℝ ↦ C *
      ((log 2) / x^(power d - δ d) +
        ((200*dimAxes ι + 1 : ℕ) : ℝ) * (log x / x^(power d - δ d)))) atTop (𝓝 0) := by
    have a := tendsto_const_nhds (x := log 2) |>.div_atTop (tendsto_rpow_atTop p)
    have b := (isLittleO_log_rpow_atTop p).tendsto_div_nhds_zero.const_mul
      ((200*dimAxes ι + 1 : ℕ) : ℝ)
    simpa only [mul_zero,add_zero] using (a.add b).const_mul C
  filter_upwards [(tends.comp tendsto_natCast_atTop_atTop).eventually
    (eventually_le_nhds (show 0 < W/16 by positivity)), eventually_gt_atTop 0] with N hn pos
  have mp := roots_pos d pos
  rw [← mul_div_assoc, div_le_iff₀ (by positivity), Showcase.qty,Nat.cast_pow,
    log_mul (by norm_num) (by positivity),log_pow]
  simp only [Function.comp_apply, ← mul_div_assoc, ← add_div,
    div_le_iff₀ (show 0 < (N:ℝ)^(power d - δ d) by positivity)] at hn
  refine hn.trans ?_
  rw [sub_eq_add_neg,rpow_add (by positivity), show
    W/16 * ((N:ℝ)^power d * (N:ℝ)^(-δ d)) = micro d N * W * (N:ℝ)^power d by
      unfold micro Showcase.rel; ring]
  exact mul_le_mul_of_nonneg_left (Nat.le_ceil _) (mul_pos (micro_pos d pos) w).le

omit [Fintype ι] in
lemma dark {W : ℝ} (w : 0 < W) :
    ∀ᶠ N in atTop, exp (-(Showcase.range ι N / 2)) * (8*W) ≤ Showcase.tiny ι N := by
  let a := 300 * dimAxes ι
  let b := 500 * dimAxes ι
  have ab : a < b := by unfold a b dimAxes; omega
  filter_upwards [apart (a : ℝ) b 4 (by exact_mod_cast ab),
    apart 0 b (4 * log (8*W)) (by exact_mod_cast Nat.zero_lt_of_lt ab)] with N h₁ h₂
  rw [rpow_natCast,rpow_natCast] at h₁
  rw [rpow_zero,mul_one,rpow_natCast] at h₂
  rw [← exp_log (show 0 < 8*W by positivity),← exp_add,Showcase.tiny,exp_le_exp]
  change -((N : ℝ)^b / 2) + _ ≤ -((N : ℝ)^a)
  linarith only [h₁,h₂]

lemma star (C : ℝ) (hc : 0 < C) : ∀ᶠ N : ℕ in atTop, (1:ℝ) / log N ≤ C :=
  (tendsto_const_nhds.div_atTop
    (tendsto_log_atTop.comp tendsto_natCast_atTop_atTop)).eventually (eventually_le_nhds hc)

lemma slopes {C : ℝ} (hc : 0 < C) : ∀ᶠ N : ℕ in atTop, (1:ℝ) / √N ≤ C :=
  (tendsto_const_nhds.div_atTop
    (tendsto_sqrt_atTop.comp tendsto_natCast_atTop_atTop)).eventually (eventually_le_nhds hc)

end Speed
end OAI.NumberTheory.BirchSwinnertonDyer.BSD.P2.Primary.Prepare
