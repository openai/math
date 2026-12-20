module

public import Mathlib.Algebra.Order.BigOperators.Expect
public import Mathlib.Analysis.Real.Sqrt
public import Mathlib.Data.Fintype.Sum

import OAI.NumberTheory.EllipticRank.Inv.Quote.Expect

/-!
# The permutation charge

Sign convention, elementary moments and summation over independent samples.
-/

@[expose] public section
noncomputable section
namespace OAI.NumberTheory.BSD.Sep

open Finset
open scoped BigOperators

def sign (b : Bool) : ℝ := if b then -1 else 1

@[simp] lemma sign_true : sign true = -1 := rfl

@[simp] lemma sign_false : sign false = 1 := rfl

lemma sign_not (b : Bool) : sign (!b) = -sign b := by cases b <;> simp

@[simp] lemma abs_sign (b : Bool) : |sign b| = 1 := by cases b <;> simp

@[simp] lemma sign_sq (b : Bool) : sign b ^ 2 = 1 := by cases b <;> simp

lemma expect_sign : 𝔼 b, sign b = 0 := by
  simp [expect_eq_sum_div_card]

variable {S P : Type*} [Fintype P]

/-- A single normalized sign charge. -/
def charge (π : S → Equiv.Perm P) (z : P ⊕ P → Bool) : S → ℝ := fun s =>
  (∑ i, sign (z (.inl i)) * sign (z (.inr (π s i)))) /
    Real.sqrt (Fintype.card P)

lemma charge_apply (π : S → Equiv.Perm P) (z : P ⊕ P → Bool) (s : S) :
    charge π z s = (∑ i, sign (z (.inl i)) * sign (z (.inr (π s i)))) /
      Real.sqrt (Fintype.card P) := rfl

section Variance

variable {I Ω : Type*} [Fintype Ω]

lemma expect_sum_sq (s : Finset I) (f : I → Ω → ℝ)
    (ho : ∀ i j, i ≠ j → 𝔼 ω, f i ω * f j ω = 0) :
    𝔼 ω, (∑ i ∈ s, f i ω) ^ 2 = ∑ i ∈ s, 𝔼 ω, (f i ω) ^ 2 := by
  simp_rw [sq, sum_mul_sum, expect_sum_comm]
  refine sum_congr rfl fun i hi => sum_eq_single_of_mem i hi ?_
  exact fun j _ h => ho i j h.symm

open EllipticRank.Inv.Palette

variable [Fintype I] [DecidableEq I] [Nonempty Ω]

lemma expect_pi_sum_sq (s : Finset I) (f : I → Ω → ℝ)
    (hc : ∀ i, 𝔼 ω, f i ω = 0) :
    𝔼 sample : I → Ω, (∑ i ∈ s, f i (sample i)) ^ 2 =
      ∑ i ∈ s, 𝔼 ω, (f i ω) ^ 2 := by
  rw [expect_sum_sq s (fun i (sample : I → Ω) => f i (sample i))]
  · exact sum_congr rfl fun i _ => expect_coord (X := fun _ : I => Ω) i (fun ω => (f i ω) ^ 2)
  · intro i j hij
    rw [expect_update _ i]
    simp [Function.update_of_ne hij.symm, ← expect_mul, hc]

end Variance

section Moments

open EllipticRank.Inv.Palette

variable [DecidableEq P] (π : S → Equiv.Perm P) (s : S)

lemma expect_charge : 𝔼 z, charge π z s = 0 := by
  simp only [charge, ← expect_div, expect_sum_comm]
  rw [sum_eq_zero, zero_div]
  intro i _
  rw [expect_update _ (.inl i)]
  simp only [Function.update_self, Function.update_of_ne (show Sum.inr _ ≠ Sum.inl i by simp),
    ← expect_mul, expect_sign, zero_mul, expect_const_zero]

variable [Nonempty P]

lemma expect_charge_sq : 𝔼 z, (charge π z s)^2 = 1 := by
  simp only [charge, div_pow, Real.sq_sqrt (by positivity : (0:ℝ) ≤ Fintype.card P), ← expect_div]
  rw [expect_sum_sq _ (fun i (z : P ⊕ P → Bool) => sign (z (.inl i)) * sign (z (.inr (π s i))))]
  · have h : (0:ℝ) < Fintype.card P := Nat.cast_pos.mpr Fintype.card_pos
    simp [mul_pow, h.ne']
  · intro i j hij
    rw [expect_update _ (.inl i)]
    have h1 (k : P) : Sum.inr k ≠ Sum.inl i := by simp
    have h2 : (Sum.inl j : P ⊕ P) ≠ Sum.inl i := by simpa using hij.symm
    simp only [Function.update_self, Function.update_of_ne (h1 _), Function.update_of_ne h2,
      ← expect_mul, expect_sign, zero_mul, expect_const_zero]

lemma expect_sum_charge_sq (n : ℕ) :
    𝔼 z : Fin n → P ⊕ P → Bool, ((∑ t, charge π (z t)) s)^2 = n := by
  simp only [sum_apply]
  rw [expect_pi_sum_sq _ (fun _ z => charge π z s) (fun _ => expect_charge ..)]
  simp [expect_charge_sq]

end Moments
end OAI.NumberTheory.BSD.Sep
