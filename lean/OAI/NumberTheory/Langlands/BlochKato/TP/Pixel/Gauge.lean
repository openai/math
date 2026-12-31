module

public import OAI.NumberTheory.Langlands.BlochKato.TP.Gentle

/-!
# Pixel: grid parameters

P9 TP.
-/

@[expose] public section

noncomputable section

namespace OAI.NumberTheory.Langlands.BlochKato.TP.Pixel

open Real Filter Topology

structure Gauge where
  T : ℝ
  high : 100 ≤ T

namespace Gauge
variable (s : Gauge)

def err := exp (-s.T)
def w := s.err / 4
def r (n : ℕ) := exp (-(6*s.T+n))
def L (n : ℕ) := 10*s.T+n
def m := ⌈exp (3*s.T)⌉₊

lemma err_pos : 0 < s.err := exp_pos _
lemma w_pos : 0 < s.w := div_pos s.err_pos (by norm_num)
lemma r_pos (n) : 0 < s.r n := exp_pos _

lemma one_le : 1 ≤ s.T := by linarith [s.high]
lemma T_le_L (n) : s.T ≤ s.L n := by unfold L; linarith [s.one_le, Nat.cast_nonneg (α := ℝ) n]
lemma L_one (n) : 1 ≤ s.L n := s.one_le.trans (s.T_le_L n)
@[simp] lemma L_zero : s.L 0 = 10*s.T := by simp [L]

lemma r_anti : Antitone s.r := by intro i j h; unfold r; gcongr

lemma r_tends : Tendsto s.r atTop (𝓝 0) := by
  exact tendsto_exp_neg_atTop_nhds_zero.comp
    (tendsto_atTop_add_const_left _ _ tendsto_natCast_atTop_atTop)

/-- Clear an exponential constant factor up to 100. -/
lemma amp {x y c : ℝ} (hc : c ≤ 100) (h : x + s.T ≤ y) :
    c * exp x ≤ exp y := by
  apply le_trans _ (exp_le_exp.mpr h)
  rw [add_comm, exp_add]
  gcongr
  linarith [add_one_le_exp s.T,s.high]

lemma fit_r (n) : 2*s.r n ≤ s.w := by
  unfold r w err
  have a : (0:ℝ) ≤ n := by positivity
  rw [le_div_iff₀ (by norm_num), mul_right_comm]
  exact s.amp (by norm_num) (by linarith [s.high])

lemma fit_m : s.m * (2 * (2 * (2 * s.r 0))) ≤ s.w := by
  have h : (s.m:ℝ) ≤ 2 * exp (3*s.T) := by
    have := one_le_exp (show 0 ≤ 3*s.T by linarith [s.high])
    exact (Nat.ceil_lt_add_one (exp_pos _).le).le.trans (by linarith)
  unfold r w err
  rw [le_div_iff₀ (by norm_num)]
  calc
    _ ≤ 2 * exp (3*s.T) * (2 * (2 * (2 * exp (-(6*s.T+(0:ℕ)))))) * 4 := by gcongr
    _ = 64 * exp (3*s.T + (-(6*s.T+(0:ℕ)))) := by rw [exp_add]; ring
    _ ≤ _ := s.amp (by norm_num) (by push_cast; linarith [s.high])

lemma cheap : exp s.T < s.m * s.err := by
  have lt : exp s.T < exp (3*s.T) * s.err := by
    rw [err, ← exp_add, exp_lt_exp]; linarith [s.high]
  exact lt.trans_le (mul_le_mul_of_nonneg_right (Nat.le_ceil _) s.err_pos.le)

lemma lip (n) : exp s.T + exp s.T / s.r n ≤ exp (s.L n) := by
  unfold r L
  rw [← exp_sub]
  have a : (0:ℝ) ≤ n := by positivity
  let y := 10*s.T+n
  have b : 2 * exp s.T ≤ exp y := s.amp (by norm_num) (by unfold y; linarith [s.high])
  have c : 2 * exp (s.T - -(6*s.T+n)) ≤ exp y :=
    s.amp (by norm_num) (by unfold y; linarith [s.high])
  change _ ≤ exp y
  linarith

lemma out (n) {d : ℝ} (h : s.r n ≤ exp s.T * d) :
    exp (-s.L n) ≤ d := by
  apply le_of_mul_le_mul_left _ (exp_pos s.T)
  apply le_trans _ h
  rw [← exp_add,r,L,exp_le_exp]
  linarith [s.high]

end Gauge

end OAI.NumberTheory.Langlands.BlochKato.TP.Pixel
