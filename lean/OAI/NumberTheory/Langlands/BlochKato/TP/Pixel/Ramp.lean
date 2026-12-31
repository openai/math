module

public import OAI.NumberTheory.Langlands.BlochKato.TP.Pixel.Gauge

/-!
# Pixel: soft trim

P9 TP.
-/

@[expose] public section

noncomputable section

namespace OAI.NumberTheory.Langlands.BlochKato.TP.Pixel

open Real

lemma pair_prod (a b x y : ℝ) :
    |a*x - b*y| ≤ |a| * |x-y| + |a-b| * |y| := by
  rw [show a*x-b*y = a*(x-y) + (a-b)*y by ring, ← abs_mul, ← abs_mul]
  exact abs_add_le ..

namespace Gauge
variable (s : Gauge)

def ramp (n : ℕ) (d : ℝ) := min 1 (max 0 ((s.w - d) / s.r n - 1))

lemma ramp_nn (n d) : 0 ≤ s.ramp n d := le_min zero_le_one (le_max_left ..)
lemma ramp_le (n d) : s.ramp n d ≤ 1 := min_le_left ..

lemma ramp_cont (n) : Continuous (s.ramp n) := by unfold ramp; fun_prop

lemma ramp_pos (n d) : 0 < s.ramp n d ↔ d < s.w - s.r n := by
  simp [ramp, lt_div_iff₀ (s.r_pos n)]
  constructor <;> intro <;> linarith

lemma ramp_full (n) {d} (h : d ≤ s.w - 2*s.r n) : s.ramp n d = 1 :=
  min_eq_left (le_max_of_le_right (by
    rw [le_sub_iff_add_le, le_div_iff₀ (s.r_pos n)]
    linarith))

lemma ramp_mono (d) : Monotone fun n => s.ramp n d := by
  intro n m h
  rcases (s.ramp_nn n d).eq_or_lt with e|p
  · exact e.symm.trans_le (s.ramp_nn _ _)
  · have hd : 0 ≤ s.w - d := by linarith [(s.ramp_pos _ _).mp p,s.r_pos n]
    have := s.r_pos m
    change s.ramp n d ≤ s.ramp m d
    unfold ramp; gcongr; exact s.r_anti h

lemma ramp_lip (n d e) : |s.ramp n d - s.ramp n e| ≤ |d-e| / s.r n := by
  have := s.r_pos n
  refine (abs_min_sub_min_le_max ..).trans (max_le (by simpa using
    (show (0:ℝ) ≤ |d-e| / s.r n by positivity)) ?_)
  refine (abs_max_sub_max_le_max ..).trans (max_le (by simpa using
    (show (0:ℝ) ≤ |d-e| / s.r n by positivity)) ?_)
  rw [sub_sub_sub_cancel_right, ← sub_div, abs_div, abs_of_pos this,
    show s.w - d - (s.w-e) = e-d by ring, abs_sub_comm]

private lemma rough {a b x y : ℝ} (ha : |a| ≤ 1) (hb : |b| ≤ 1) (z : x = 0 ∨ y = 0) :
    |a*x - b*y| ≤ |x-y| := by
  rcases z with rfl|rfl
  · simpa [abs_mul] using mul_le_mul_of_nonneg_right hb (abs_nonneg y)
  · simpa [abs_mul] using mul_le_mul_of_nonneg_right ha (abs_nonneg x)

lemma ink_lip (n) {x y d e A u : ℝ} (hu : 0 ≤ u) (hx : 0 ≤ x) (hy : 0 ≤ y)
    (hy' : y ≤ A) (lip : |x-y| ≤ A * exp s.T * u)
    (de : 0 < x → 0 < y → |d-e| ≤ exp s.T * u) :
    |s.ramp n d * x - s.ramp n e * y| ≤ A * exp (s.L n) * u := by
  have ha z : |s.ramp n z| ≤ 1 := by rw [abs_of_nonneg (s.ramp_nn ..)]; exact s.ramp_le ..
  have hp := hy.trans hy'
  by_cases z : x = 0 ∨ y = 0
  · refine (rough (ha d) (ha e) z).trans (lip.trans ?_)
    gcongr; exact s.T_le_L n
  push Not at z
  have hde := de (lt_of_le_of_ne hx (Ne.symm z.1)) (lt_of_le_of_ne hy (Ne.symm z.2))
  apply (pair_prod ..).trans
  have hram : |s.ramp n d - s.ramp n e| ≤ exp s.T * u / s.r n :=
    (s.ramp_lip ..).trans (div_le_div_of_nonneg_right hde (s.r_pos n).le)
  calc
    _ ≤ 1 * (A * exp s.T * u) + exp s.T * u / s.r n * A := by
      have := s.r_pos n
      rw [abs_of_nonneg hy]
      gcongr
      exact ha d
    _ = A * (exp s.T + exp s.T / s.r n) * u := by ring
    _ ≤ _ := by gcongr; exact s.lip n

end Gauge
end OAI.NumberTheory.Langlands.BlochKato.TP.Pixel
