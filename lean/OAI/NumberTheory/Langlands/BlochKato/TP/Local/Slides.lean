module

public import Mathlib.Basic.Real.Basic
import Mathlib.Algebra.Order.Archimedean.Real.Basic
import Mathlib.Algebra.Order.BigOperators.Group.Finset
import Mathlib.Tactic.Linarith

/-!
# An elementary length-linearity criterion

Used in TP with approximate translations between depth windows.
-/

@[expose] public section

namespace OAI.NumberTheory.Langlands.BlochKato.TP.Local

/-- An additive nonnegative interval functional whose value can only
increase on sliding to a longer interval. -/
structure Slides (f : ℝ → ℝ → ℝ) : Prop where
  nonneg : ∀ {a b}, a ≤ b → 0 ≤ f a b
  add : ∀ {a b c}, a ≤ b → b ≤ c → f a b + f b c = f a c
  shift : ∀ {a b c d}, a ≤ b → a < c → b - a < d - c → f a b ≤ f c d
  back : ∀ {a b c d}, a ≤ b → c < a → b - a < d - c → f a b ≤ f c d

namespace Slides

variable {f : ℝ → ℝ → ℝ} (h : Slides f)
include h

lemma self (a : ℝ) : f a a = 0 := by linarith [h.add (le_refl a) le_rfl]

lemma le {a b c d : ℝ} (hab : a ≤ b) (lt : b - a < d - c) : f a b ≤ f c d := by
  rcases lt_trichotomy a c with s | rfl | s
  · exact h.shift hab s lt
  · have v : b ≤ d := by linarith
    linarith [h.add hab v, h.nonneg v]
  · exact h.back hab s lt


open Finset in
private lemma split (a : ℝ) {x : ℝ} (hx : 0 ≤ x) (n : ℕ) :
    f a (a + n * x) = ∑ i ∈ range n, f (a + i * x) (a + (i + 1 : ℕ) * x) := by
  induction n with
  | zero => simp [h.self]
  | succ n ih =>
    rw [sum_range_succ, ← ih]
    refine (h.add (le_add_of_nonneg_right (mul_nonneg (Nat.cast_nonneg _) hx)) ?_).symm
    push_cast; linarith

open Finset in
private lemma cmp (a c : ℝ) {x y : ℝ} (hx : 0 ≤ x) (lt : x < y) (m n : ℕ) :
    n * f a (a + m * x) ≤ m * f c (c + n * y) := by
  rw [h.split a hx, h.split c (hx.trans lt.le),
    ← show ∀ (m : ℕ) (t : ℝ), (∑ _ ∈ range m, t) = m * t by simp,
    ← show ∀ (m : ℕ) (t : ℝ), (∑ _ ∈ range m, t) = m * t by simp,
    sum_comm]
  apply sum_le_sum
  intro i _
  apply sum_le_sum
  intro j _
  apply h.le <;> push_cast <;> linarith


private lemma linear_le {a b c d : ℝ} (hab : a < b) (hcd : c < d) :
    f a b ≤ (b - a) / (d - c) * f c d := by
  set r := (b - a) / (d - c)
  have hp := sub_pos.mpr hab
  have hq := sub_pos.mpr hcd
  by_contra! hlt
  have v := sub_pos.mpr hlt
  obtain ⟨n, hn⟩ := exists_nat_gt (f c d / (f a b - r * f c d))
  have h0 := h.nonneg hcd.le
  have hn0 := lt_of_le_of_lt (div_nonneg h0 v.le) hn
  rw [div_lt_iff₀ v] at hn
  let m := ⌊r * n⌋₊ + 1
  have hm0 : (0 : ℝ) < m := Nat.cast_pos.mpr (Nat.succ_pos _)
  have hl : r * n < m := by
    simpa only [m, Nat.cast_add, Nat.cast_one] using Nat.lt_floor_add_one (r * n)
  have hu : (m : ℝ) ≤ r * n + 1 := by
    rw [Nat.cast_add, Nat.cast_one]
    exact add_le_add_left (Nat.floor_le (mul_nonneg (div_nonneg hp.le hq.le) hn0.le)) _
  have hxy : (b - a) / m < (d - c) / n := by
    rw [div_lt_div_iff₀ hm0 hn0]
    dsimp [r] at hl
    rw [div_mul_eq_mul_div, div_lt_iff₀ hq, mul_comm (m : ℝ)] at hl
    exact hl

  have cmp := h.cmp a c (div_nonneg hp.le hm0.le) hxy m n
  rw [mul_div_cancel₀ _ hm0.ne', add_sub_cancel,
    mul_div_cancel₀ _ hn0.ne', add_sub_cancel] at cmp
  linarith [mul_le_mul_of_nonneg_right hu h0]

lemma linear {a b : ℝ} (hab : a ≤ b) : f a b = (b - a) * f 0 1 := by
  rcases hab.eq_or_lt with rfl | lt
  · simp [h.self]
  refine le_antisymm ?_ ?_
  · simpa using h.linear_le lt zero_lt_one
  · have hb := h.linear_le zero_lt_one lt
    rw [sub_zero, one_div_mul_eq_div, le_div_iff₀ (sub_pos.mpr lt)] at hb
    rwa [mul_comm]

end Slides

end OAI.NumberTheory.Langlands.BlochKato.TP.Local
