module

public import Mathlib.RingTheory.Int.Basic
import Mathlib.Data.Int.ModEq
import Mathlib.Tactic.IntervalCases

/-!
# Elementary arithmetic helpers for the (4,4,3) signature
-/

set_option autoImplicit false

namespace OAI.NumberTheory.Beal.QuarticCube

public section

lemma cop3 {a : ℤ} : IsCoprime a 3 ↔ ¬ 3 ∣ a :=
  isCoprime_comm.trans Int.prime_three.coprime_iff_not_dvd

lemma pow_rem (a m : ℤ) (n : ℕ) : a ^ n % m = (a % m) ^ n % m := by
  change a ^ n ≡ (a % m) ^ n [ZMOD m]
  apply Int.ModEq.pow
  simp [Int.ModEq]

lemma sq3 (a : ℤ) : (a % 3 = 0 ∧ a ^ 2 % 3 = 0) ∨ (a % 3 ≠ 0 ∧ a ^ 2 % 3 = 1) := by
  have h₁ : 0 ≤ a % 3 := by omega
  have h₂ : a % 3 ≤ 2 := by omega
  rw [pow_rem]
  interval_cases a % 3 <;> decide

lemma sq8 (a : ℤ) :
    (a % 2 = 0 ∧ (a ^ 2 % 8 = 0 ∨ a ^ 2 % 8 = 4)) ∨
    (a % 2 = 1 ∧ a ^ 2 % 8 = 1) := by
  have h₁ : 0 ≤ a % 8 := by omega
  have h₂ : a % 8 ≤ 7 := by omega
  rw [pow_rem, show a % 2 = a % 8 % 2 by omega]
  interval_cases a % 8 <;> decide

lemma fourth8 (a : ℤ) :
    (a % 2 = 0 ∧ a ^ 4 % 8 = 0) ∨ (a % 2 = 1 ∧ a ^ 4 % 8 = 1) := by
  have h₁ : 0 ≤ a % 8 := by omega
  have h₂ : a % 8 ≤ 7 := by omega
  rw [pow_rem, show a % 2 = a % 8 % 2 by omega]
  interval_cases a % 8 <;> decide

lemma cube3 (a : ℤ) : a ^ 3 % 3 = a % 3 := by
  have h₁ : 0 ≤ a % 3 := by omega
  have h₂ : a % 3 ≤ 2 := by omega
  rw [pow_rem]
  interval_cases a % 3 <;> decide

lemma cube4 (a : ℤ) :
    (a % 2 = 0 ∧ a ^ 3 % 4 = 0) ∨ (a % 2 = 1 ∧ a ^ 3 % 4 = a % 4) := by
  have h₁ : 0 ≤ a % 4 := by omega
  have h₂ : a % 4 ≤ 3 := by omega
  rw [pow_rem, show a % 2 = a % 4 % 2 by omega]
  interval_cases a % 4 <;> decide

lemma odd_or_odd {x y : ℤ} (h : IsCoprime x y) : Odd x ∨ Odd y := by
  by_cases he : 2 ∣ y
  · exact .inl (Int.isCoprime_two_right.mp (h.of_isCoprime_of_dvd_right he))
  · right; rw [Int.odd_iff]; omega

end
end OAI.NumberTheory.Beal.QuarticCube
