module

public import Mathlib.Algebra.Order.Archimedean.Real.Basic
import Mathlib.Tactic.Linarith
import Mathlib.Tactic.LinearCombination

/-!
# Mesh induction and triangle areas
-/

public section
noncomputable section
namespace OAI.NumberTheory.BSD.RADCOM.C04.Diagonal
open Set

variable {a b : ℝ}

/-- Induct through the interval `[a,b]`, using steps of size at most ε. -/
theorem march {ε : ℝ} (he : 0 < ε) (hab : a ≤ b) (P : ℝ → Prop)
    (ha : P a)
    (step : ∀ x y, a ≤ x → x ≤ y → y ≤ b → y - x ≤ ε → P x → P y) : P b := by
  obtain ⟨n, hn⟩ := exists_nat_gt ((b - a) / ε)
  rw [div_lt_iff₀ he] at hn
  suffices h : ∀ n : ℕ, ∀ y, a ≤ y → y ≤ b → y - a ≤ n * ε → P y from
    h n b hab le_rfl hn.le
  intro n
  induction n with
  | zero =>
    intro y hay _ h
    rw [Nat.cast_zero, zero_mul, sub_nonpos] at h
    exact (h.antisymm hay).symm ▸ ha
  | succ n ih =>
    intro y hay hyb h
    rw [Nat.cast_succ, add_mul, one_mul] at h
    by_cases h' : y - a ≤ ε
    · exact step a y le_rfl hay hyb h' ha
    push Not at h'
    have hx : a ≤ y - ε := by linarith
    have hxy := sub_le_self y he.le
    exact step _ _ hx hxy hyb (by linarith) (ih _ hx (hxy.trans hyb) (by linarith))

theorem le_of_mult_eps {x y : ℝ} (C : ℝ)
    (h : ∀ ε : ℝ, 0 < ε → x ≤ y + C * ε) : x ≤ y := by
  rcases le_or_gt C 0 with hC | hC
  · exact (h 1 one_pos).trans (by linarith)
  by_contra! hn
  have hh := h (((x - y) / 2) / C) (div_pos (by linarith) hC)
  rw [mul_div_cancel₀ _ hC.ne'] at hh
  linarith

theorem end_le_start {g : ℝ → ℝ} (hab : a ≤ b) (R : ℝ) (hR : 0 ≤ R)
    (h : ∀ x y, a ≤ x → x ≤ y → y ≤ b → g y - g x ≤ R * (y - x)^2) :
    g b ≤ g a := by
  apply le_of_mult_eps (R * (b - a))
  intro ε he
  apply march he hab (fun x => g x ≤ g a + R * (x - a) * ε) (by simp)
  intro x y hax hxy hyb hstep hx
  have h' := mul_le_mul_of_nonneg_left hstep (mul_nonneg hR (sub_nonneg.mpr hxy))
  linear_combination hx + h x y hax hxy hyb + h'

theorem triangle_lower (g : ℝ → ℝ) (hab : a ≤ b) (R t : ℝ) (hR : 0 ≤ R)
    (h : ∀ x y, a ≤ x → x ≤ y → y ≤ b →
      R * ((y - x) * (t - y)) ≤ g y - g x) :
    R * (((t - a)^2 - (t - b)^2) / 2) ≤ g b - g a := by
  have he := end_le_start (g := fun x => -(R * (t - x)^2 / 2) - g x)
    hab (R / 2) (by linarith : 0 ≤ R / 2) (by
      intro x y hax hxy hyb
      linear_combination h x y hax hxy hyb)
  linear_combination he

private theorem triangle_step (t x y : ℝ) (h : x ≤ y) :
    (y - x) * max (t - x) 0 -
      ((max (t - x) 0)^2 - (max (t - y) 0)^2) / 2 ≤ (y - x)^2 / 2 := by
  rcases le_total (t - x) 0 with hx | hx
  · rw [max_eq_right hx, max_eq_right (by linarith : t - y ≤ 0)]
    linear_combination sq_nonneg (y - x) / 2
  rw [max_eq_left hx]
  rcases le_total (t - y) 0 with hy | hy
  · rw [max_eq_right hy]
    linear_combination sq_nonneg (t - y) / 2
  rw [max_eq_left hy]
  linear_combination

theorem triangle_upper (g : ℝ → ℝ) (hab : a ≤ b) (R t : ℝ) (hR : 0 ≤ R)
    (h : ∀ x y, a ≤ x → x ≤ y → y ≤ b →
      g y - g x ≤ R * ((y - x) * max (t - x) 0)) :
    g b - g a ≤ R * (((max (t - a) 0)^2 - (max (t - b) 0)^2) / 2) := by
  have he := end_le_start (g := fun x => g x + R * (max (t - x) 0)^2 / 2)
    hab (R / 2) (by linarith : 0 ≤ R / 2) (by
      intro x y hax hxy hyb
      linear_combination h x y hax hxy hyb + R * triangle_step t x y hxy)
  linear_combination he

end OAI.NumberTheory.BSD.RADCOM.C04.Diagonal
