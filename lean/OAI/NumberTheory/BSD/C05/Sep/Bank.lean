module

public import OAI.NumberTheory.BSD.C05.Sep.Pairing
public import Mathlib.Logic.Equiv.Sum

import Mathlib.Algebra.BigOperators.Field
import OAI.NumberTheory.EllipticRank.Inv.Quote.Expect
import OAI.NumberTheory.RankCircuits.Cash

/-!
# Bank exchanges

For positions in a sample `t`, exchange the left position `i`
with right position `σ s i`. This is the conjugate of fixed
exchanges by the right-bank permutation.

For charge widths, partial sums on `t` give a lower bound on
the full two-bank charge. Indeed flipping all x signs except
at left positions `i ∈ t` cancels the unwanted terms.
-/

@[expose] public section
noncomputable section

namespace OAI.NumberTheory.BSD.Sep.Bank

open Finset
open Equiv (Perm)
open scoped Classical BigOperators

variable {S P : Type} (σ : S → Perm P) (t : Finset P)

def toggler : P ⊕ P → P ⊕ P
  | .inl i => if i ∈ t then .inr i else .inl i
  | .inr j => if j ∈ t then .inl j else .inr j

lemma involutive : Function.Involutive (toggler t) := by
  rintro (i | i) <;> by_cases h : i ∈ t <;> simp [toggler, h]

def toggle : Perm (P ⊕ P) := (involutive t).toPerm

def right : S → Perm (P ⊕ P) := fun s => Equiv.sumCongr (Equiv.refl _) (σ s)

def exchange : S → Perm (P ⊕ P) :=
  right σ * (fun _ => toggle t) * (right σ)⁻¹

lemma exchange_inl (s : S) (i : P) :
    exchange σ t s (.inl i) = if i ∈ t then .inr (σ s i) else .inl i := by
  change right σ s (toggler t (.inl i)) = _
  rw [toggler]
  split <;> rfl

lemma exchange_inr (s : S) (j : P) :
    exchange σ t s (.inr j) =
      if (σ s).symm j ∈ t then .inl ((σ s).symm j) else .inr j := by
  change right σ s (toggler t (.inr ((σ s).symm j))) = _
  rw [toggler]
  split
  · rfl
  · simp [right]

lemma to_right (s : S) (i j : P) :
    exchange σ t s (.inl i) = .inr j ↔ i ∈ t ∧ σ s i = j := by
  rw [exchange_inl]
  split <;> simp_all

lemma to_left (s : S) (i j : P) :
    exchange σ t s (.inr j) = .inl i ↔ i ∈ t ∧ σ s i = j := by
  rw [exchange_inr, ← (σ s).eq_symm_apply]
  split <;> simp <;> grind

section Width

variable {n : ℕ}

private def twist : Perm (P ⊕ P → Row n) :=
  Equiv.piCongrRight fun
    | .inl i => if i ∈ t then Equiv.refl _ else negateRow
    | .inr _ => negateRow

variable [Fintype P]

private lemma split_charge (x y : P ⊕ P → Row n) :
    partialSum (exchange σ t) y x univ +
      partialSum (exchange σ t) y (twist t x) univ =
    Real.sqrt 2 • partialSum σ (fun j => y (.inr j)) (fun i => x (.inl i)) t := by
  ext s
  simp only [partialSum, Pi.add_apply, Pi.smul_apply, Finset.sum_apply, ← sum_add_distrib,
    Fintype.sum_sum_type, smul_eq_mul]
  rw [mul_sum, ← sum_subset (subset_univ t)]
  · refine sum_congr rfl (fun i hi => ?_)
    have hs : Real.sqrt (Fintype.card (P ⊕ P)) = Real.sqrt 2 * Real.sqrt (Fintype.card P) := by
      rw [← Real.sqrt_mul (by norm_num), Fintype.card_sum, Nat.cast_add, two_mul]
    simp only [inc, exchange_inl, ite_eq_left hi, hs]
    simp [twist, hi, dot_neg]
    have : (Real.sqrt 2)⁻¹ = Real.sqrt 2 / 2 := by cash
    simp only [div_eq_mul_inv, mul_inv_rev]
    rw [this]
    ring
  · intro i _ hi
    simp [inc, twist, hi, dot_neg]
    ring

variable [DecidableEq P]

open EllipticRank.Inv.Palette in
private lemma expect_split (f : (P → Row n) → (P → Row n) → ℝ) :
    𝔼 y : P ⊕ P → Row n, f (fun i => y (.inl i)) (fun i => y (.inr i)) =
      𝔼 a, 𝔼 b, f a b :=
  (Fintype.expect_equiv (Equiv.sumArrowEquivProdArrow ..) _ (fun p => f p.1 p.2)
    (fun _ => rfl)).trans (expect_prod _)

variable (w : (S → ℝ) → ℝ)

lemma full_width (n : ℕ) (h_add : ∀ a b, w (a + b) ≤ w a + w b)
    (h_mul : ∀ a, w (Real.sqrt 2 • a) = Real.sqrt 2 * w a) :
    Real.sqrt 2 * (𝔼 y : P → Row n, 𝔼 x, w (partialSum σ y x t)) ≤
      2 * (𝔼 y : P ⊕ P → Row n, 𝔼 x, w (partialSum (exchange σ t) y x univ)) := by
  let rhs (y x : P ⊕ P → Row n) := w (partialSum (exchange σ t) y x univ)
  have hy (y : P ⊕ P → Row n) :
      Real.sqrt 2 * (𝔼 x, w (partialSum σ (fun j => y (.inr j)) x t)) ≤
        2 * (𝔼 x, rhs y x) := by
    have h : (𝔼 x, rhs y x) = 𝔼 x, rhs y (twist t x) :=
      (Fintype.expect_equiv (twist t) _ _ (fun _ => rfl)).symm
    have l := expect_split (fun x _ => w (partialSum σ (fun j => y (.inr j)) x t))
    simp only [Fintype.expect_const] at l
    rw [← l, mul_expect, two_mul]
    nth_rw 2 [h]
    rw [← expect_add_distrib]
    refine expect_le_expect (fun x _ => ?_)
    rw [← h_mul, ← split_charge]
    exact h_add _ _
  have l := expect_split (fun _ (y : P → Row n) => 𝔼 x, w (partialSum σ y x t))
  rw [Fintype.expect_const] at l
  rw [← l, mul_expect, mul_expect]
  exact expect_le_expect (fun y _ => hy y)

end Width

end OAI.NumberTheory.BSD.Sep.Bank
