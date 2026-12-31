module

public import OAI.NumberTheory.Langlands.BlochKato.TP.Studio.HB
import Mathlib.Tactic.LinearCombination

/-! Numerical bills. -/

open OAI.NumberTheory.Langlands.BlochKato

variable {epochIndex : Unit} [epoch : TP.Epoch epochIndex]

@[expose] public noncomputable section

namespace OAI.NumberTheory.Langlands.BlochKato.TP.Gait.Wing

open Studio
open scoped Slices

variable {I : ℕ → Type}
variable {p : HB I}

structure Hot (p : HB I) : Prop where
  big (c : ℝ) : HB.const I c ≤ p

namespace Hot

variable (h : Hot p)
include h

lemma one : 1 ≤ p := by simpa using h.big 1
lemma nn : 0 ≤ p := zero_le_one.trans h.one

lemma grow (a b : ℕ) (le : a ≤ b) : p^a ≤ p^b := pow_le_pow_right₀ h.one le

lemma boost (n a b : ℕ) (lt : a < b) : n * p^a ≤ p^b :=
  calc
    _ ≤ p * p^a := mul_le_mul_of_nonneg_right (by simpa using h.big n) (pow_nonneg h.nn _)
    _ = p^(a+1) := (pow_succ' ..).symm
    _ ≤ p^b := h.grow _ _ lt

lemma two (a b : ℕ) (lt : a < b) : 2 * p^a ≤ p^b :=
  h.boost 2 _ _ lt

lemma poly (b : ℕ) (hb : 1 ≤ b) : p ≤ p^b := by simpa using h.grow _ _ hb

lemma expense (c : ℝ) : HB.const I c + p^10 + p^10 ≤ 3 * p^10 := by
  linear_combination h.big c + h.poly 10 (by decide)

end Hot

structure Speed (p q front back : HB I) : Prop extends Hot p where
  f0 : 0 ≤ front
  bv : back ≤ p
  inv : front * back = 1
  gear : 10^8 * front * p^10 ≤ q^10

namespace Speed

variable {q f b : HB I} (s : Speed p q f b)
include s

lemma floor : p^9 ≤ f * p^10 := by
  have h := s.f0
  have k := s.toHot.nn
  linear_combination f * p^9 * s.bv - p^9 * s.inv

lemma floor_q : p^9 ≤ q^10 := by
  apply s.floor.trans
  refine le_trans ?_ s.gear
  rw [mul_assoc]
  exact le_mul_of_one_le_left (mul_nonneg s.f0 (pow_nonneg s.toHot.nn _)) (by norm_num)

lemma forward (C : ℝ) : 100 * (HB.const I C * p + f * (2*p^10)) ≤ q^10 := by
  have c : (0:HB I) ≤ 100 := by norm_num
  have h : HB.const I C * p ≤ f * p^10 :=
    calc
      _ ≤ p^2 := by
        rw [sq]
        exact mul_le_mul_of_nonneg_right (s.big _) s.toHot.nn
      _ ≤ p^9 := s.toHot.grow _ _ (by decide)
      _ ≤ _ := s.floor
  calc
    _ ≤ 300 * (f * p^10) := by linear_combination 100 * h
    _ ≤ 10^8 * f * p^10 := by
      rw [mul_assoc (_ ^ _)]
      exact mul_le_mul_of_nonneg_right (by norm_num) (mul_nonneg s.f0 (pow_nonneg s.toHot.nn _))
    _ ≤ _ := s.gear

lemma backward (C : ℝ) : 100 * (HB.const I C * p + b * p^3) ≤ p^5 := by
  have hp := s.toHot.nn
  have a : HB.const I C * p ≤ p^4 :=
    calc
      _ ≤ p^2 := by linear_combination p * s.big C
      _ ≤ _ := s.toHot.grow _ _ (by decide)
  have d : b * p^3 ≤ p^4 := by linear_combination p^3 * s.bv
  calc
    _ ≤ 200 * p^4 := by
      have c : (0:HB I) ≤ 100 := by norm_num
      linear_combination 100 * a + 100 * d
    _ ≤ _ := s.toHot.boost 200 _ _ (by decide)

end Speed
end OAI.NumberTheory.Langlands.BlochKato.TP.Gait.Wing
