module

public import Mathlib.Algebra.BigOperators.Finprod

/-!
# Indicator coefficients for finite tensor identities
-/

@[expose] public section
noncomputable section

namespace OAI.Geometry.Langlands.EF

variable {P Q : Prop} {R : Type*}

section

variable [Zero R] [One R]

open Classical in
def ivR (P : Prop) : R := if P then 1 else 0

theorem ivR_eq_one (h : P) : (ivR P : R) = 1 := by simp [ivR, h]

theorem ivR_eq_zero (h : ¬ P) : (ivR P : R) = 0 := by simp [ivR, h]

@[simp] theorem ivR_true : (ivR True : R) = 1 := ivR_eq_one trivial

@[simp] theorem ivR_false : (ivR False : R) = 0 := ivR_eq_zero not_false

theorem ivR_of_ne_zero (h : (ivR P : R) ≠ 0) : P := by
  by_contra hn
  exact h (ivR_eq_zero hn)

theorem ivR_congr (h : P ↔ Q) : (ivR P : R) = ivR Q := by rw [h]

end

theorem ivR_and [MonoidWithZero R] (P Q : Prop) :
    (ivR (P ∧ Q) : R) = ivR P * ivR Q := by
  by_cases h : P <;> simp [h]

theorem ivR_forall [CommMonoidWithZero R] {α : Type*} [Finite α] (p : α → Prop) :
    (ivR (∀ a, p a) : R) = ∏ᶠ a, ivR (p a) := by
  by_cases h : ∀ a, p a
  · simp [h]
  · rw [ivR_eq_zero h]
    obtain ⟨a, ha⟩ := not_forall.mp h
    exact (finprod_eq_zero _ a (ivR_eq_zero ha) (Set.toFinite _)).symm


section

variable [Semiring R] {α : Type*}

theorem ivR_elim (x : α) (f : α → R) :
    (∑ᶠ a, ivR (a = x) * f a) = f x := by
  rw [finsum_eq_single _ x]
  · simp
  · intro a ha; rw [ivR_eq_zero ha, zero_mul]

theorem ivR_mul_eq (x y : R) (h : P → x = y) :
    ivR P * x = ivR P * y := by
  by_cases p : P
  · rw [h p]
  · rw [ivR_eq_zero p, zero_mul, zero_mul]

@[simp] theorem map_ivR {S : Type*} [Semiring S] (f : R →+* S) (P : Prop) :
    f (ivR P) = ivR P := by by_cases h : P <;> simp [h]

@[simp] theorem ivR_natCast (P : Prop) :
    (↑(ivR P : ℕ) : R) = ivR P := by by_cases h : P <;> simp [h]

end

@[simp] theorem ivR_intCast [Ring R] (P : Prop) :
    (↑(ivR P : ℤ) : R) = ivR P := by by_cases h : P <;> simp [h]

end OAI.Geometry.Langlands.EF
