module

public import OAI.NumberTheory.BSD.C05.Sep.Charge

import Mathlib.Algebra.BigOperators.Field
import OAI.NumberTheory.EllipticRank.Inv.Quote.Expect
import OAI.NumberTheory.RankCircuits.Cash

/-!
Normalized dot products of sign vectors. Given second-bank labels,
a permutation charge is a Rademacher process. We record its directions,
second moments and clipping decomposition.
-/

@[expose] public section
noncomputable section

namespace OAI.NumberTheory.BSD.Sep

open Finset
open scoped BigOperators

variable {n : ℕ}

abbrev Row (n : ℕ) := Fin n → Bool

def dot (x y : Row n) : ℝ :=
  (∑ k, sign (x k) * sign (y k)) / Real.sqrt n

def clamp (B t : ℝ) : ℝ := max (-B) (min B t)

lemma abs_clamp {B : ℝ} (h : 0 ≤ B) (t : ℝ) : |clamp B t| ≤ B := by
  cash unfold [clamp]

lemma clamp_neg {B : ℝ} (h : 0 ≤ B) (t : ℝ) : clamp B (-t) = -clamp B t := by
  cash unfold [clamp]

lemma clamp_error_sq {B : ℝ} (h : 0 < B) (t : ℝ) :
    (t - clamp B t)^2 ≤ t^4 / B^2 := by
  have : |t - clamp B t| ≤ t ^ 2 / B := by cash unfold [clamp]
  rw [show t^4 = (t^2)^2 by ring, ← div_pow]
  exact sq_le_sq.mpr (this.trans (le_abs_self _))

def negateRow : Equiv.Perm (Row n) where
  toFun x i := !(x i)
  invFun x i := !(x i)
  left_inv _ := funext fun _ => Bool.not_not _
  right_inv _ := funext fun _ => Bool.not_not _

lemma dot_neg (x y : Row n) :
    dot (negateRow x) y = -dot x y := by
  simp [dot, negateRow, sign_not, neg_div]

lemma dot_odd_mean (y : Row n) (f : ℝ → ℝ) (hf : ∀ t, f (-t) = -f t) :
    𝔼 x, f (dot x y) = 0 := by
  have : -(𝔼 x, f (dot x y)) = 𝔼 x, f (dot x y) := by
    rw [← expect_neg_distrib]
    exact Fintype.expect_equiv negateRow _ _ (fun x => by rw [dot_neg, hf])
  cash

section Moments

open EllipticRank.Inv.Palette

variable (y : Row n)

private def raw (s : Finset (Fin n)) (x : Row n) : ℝ :=
  ∑ i ∈ s, sign (x i) * sign (y i)

private lemma second (s : Finset (Fin n)) :
    𝔼 x, raw y s x ^ 2 = s.card := by
  unfold raw
  rw [expect_pi_sum_sq s (fun i b => sign b * sign (y i))]
  · simp only [mul_pow, sign_sq, mul_one, Fintype.expect_const, sum_const, nsmul_eq_mul]
  · intro i
    rw [← expect_mul, expect_sign, zero_mul]

private lemma step (u : Bool) (v : ℝ) :
    𝔼 b, (sign b * sign u + v) ^ 4 = v ^ 4 + 6 * v ^ 2 + 1 := by
  cases u <;> simp [expect_eq_sum_div_card] <;> ring

private lemma fourth (s : Finset (Fin n)) :
    𝔼 x, raw y s x ^ 4 ≤ 3 * (s.card : ℝ) ^ 2 := by
  induction s using Finset.induction_on with
  | empty => simp [raw]
  | @insert i s hi ih =>
    have h (x : Row n) (b : Bool) :
        raw y (insert i s) (Function.update x i b) =
          sign b * sign (y i) + raw y s x := by
      rw [raw, sum_insert hi, Function.update_self]
      congr 1
      exact sum_congr rfl (fun j hj => by rw [Function.update_of_ne (ne_of_mem_of_not_mem hj hi)])
    rw [expect_update _ i, card_insert_of_notMem hi]
    simp only [h, step, expect_add_distrib, ← mul_expect, second, Fintype.expect_const]
    cash

lemma dot_second (hn : 0 < n) : 𝔼 x, dot x y ^ 2 = 1 := by
  have hn' : (0 : ℝ) < n := by exact_mod_cast hn
  change 𝔼 x, (raw y univ x / _) ^ 2 = _
  simp_rw [div_pow]
  rw [← expect_div, second, card_univ, Fintype.card_fin, Real.sq_sqrt hn'.le, div_self hn'.ne']

lemma dot_fourth (hn : 0 < n) : 𝔼 x, dot x y ^ 4 ≤ 3 := by
  have hn' : (0 : ℝ) < n := by exact_mod_cast hn
  have h : (Real.sqrt n)^4 = (n : ℝ)^2 := by
    rw [show 4 = 2 * 2 by rfl, pow_mul, Real.sq_sqrt hn'.le]
  change 𝔼 x, (raw y univ x / _) ^ 4 ≤ _
  simp_rw [div_pow]
  rw [← expect_div, h, div_le_iff₀ (by positivity)]
  simpa using fourth y univ

end Moments

section Charge

variable {S P : Type} [Fintype P] (π : S → Equiv.Perm P)
  (y x : P → Row n)

local notation "r" => Fintype.card P

/-- Summand of normalized charge. -/
def inc (i : P) (s : S) : ℝ :=
  dot (x i) (y (π s i)) / Real.sqrt r

def cappedInc (B : ℝ) (i : P) (s : S) : ℝ :=
  clamp B (dot (x i) (y (π s i))) / Real.sqrt r

lemma abs_cappedInc {B : ℝ} (h : 0 ≤ B) (i : P) (s : S) :
    |cappedInc π y x B i s| ≤ B / Real.sqrt r := by
  rw [cappedInc, abs_div, abs_of_nonneg (Real.sqrt_nonneg _)]
  exact div_le_div_of_nonneg_right (abs_clamp h _) (Real.sqrt_nonneg _)

/-- Normalized partial charge. -/
def partialSum (t : Finset P) : S → ℝ :=
  ∑ i ∈ t, inc π y x i

def cappedSum (B : ℝ) (t : Finset P) : S → ℝ :=
  ∑ i ∈ t, cappedInc π y x B i

variable [Nonempty P] [DecidableEq P]

set_option backward.isDefEq.respectTransparency false in
lemma full_sum_second (hn : 0 < n) (s : S) :
    𝔼 x, partialSum π y x univ s ^ 2 = 1 := by
  simp only [partialSum, Finset.sum_apply, inc, ← sum_div, div_pow, ← expect_div]
  rw [expect_pi_sum_sq _ (fun i x => dot x (y (π s i)))]
  · simp [dot_second _ hn, Real.sq_sqrt, Fintype.card_ne_zero]
  · exact fun i => dot_odd_mean _ id (fun _ => rfl)

set_option backward.isDefEq.respectTransparency false in
lemma clipping_second (hn : 0 < n) {B : ℝ} (hB : 0 < B) (t : Finset P) (s : S) :
    𝔼 x, (partialSum π y x t s - cappedSum π y x B t s) ^ 2 ≤ 3 / B^2 := by
  let f u := u - clamp B u
  have hr : (0:ℝ) < r := Nat.cast_pos.mpr Fintype.card_pos
  simp only [partialSum, cappedSum, Finset.sum_apply, ← sum_sub_distrib, inc, cappedInc,
    ← sub_div, ← sum_div, div_pow, ← expect_div]
  rw [expect_pi_sum_sq _ (fun i x => f (dot x (y (π s i))))]
  · have hi (z : Row n) : 𝔼 x, f (dot x z) ^ 2 ≤ 3 / B^2 := by
      refine (expect_le_expect (fun x _ => clamp_error_sq hB (dot x z))).trans ?_
      rw [← expect_div]
      exact div_le_div_of_nonneg_right (dot_fourth _ hn) (sq_nonneg _)
    rw [Real.sq_sqrt hr.le, div_le_iff₀ hr]
    refine (sum_le_sum (fun i _ => hi (y (π s i)))).trans ?_
    rw [sum_const, nsmul_eq_mul]
    cash [card_le_univ t]
  · intro i
    exact dot_odd_mean _ f (fun _ => by simp [f, clamp_neg hB.le]; ring)

end Charge

section Direction

variable {S P : Type} [Fintype P] (π : S → Equiv.Perm P)
  (y : P → Row n)

local notation "r" => Fintype.card P

/-- Directions of the normalized charge process in the first bank. -/
def direction (ik : P × Fin n) (s : S) : ℝ :=
  sign (y (π s ik.1) ik.2) / Real.sqrt n / Real.sqrt r

lemma direction_norm [Nonempty P] (hn : 0 < n) (s : S) :
    ∑ ik, direction π y ik s ^ 2 = 1 := by
  have hr : (0:ℝ) < r := Nat.cast_pos.mpr Fintype.card_pos
  have hn' : (0:ℝ) < n := Nat.cast_pos.mpr hn
  simp [direction, div_pow, Real.sq_sqrt]
  cash

lemma full_sum_direction (z : P × Fin n → Bool) :
    partialSum π y (Function.curry z) univ =
      ∑ ik, sign (z ik) • direction π y ik := by
  ext
  simp [partialSum, inc, dot, direction, Function.curry, Fintype.sum_prod_type,
    ← mul_div_assoc, ← sum_div]

end Direction

section Samples

variable {S P : Type} [Fintype P] (π : S → Equiv.Perm P)

omit [Fintype P] in
def samplesEquiv (n : ℕ) (P : Type) :
    ((P → Row n) × (P → Row n)) ≃ (Fin n → P ⊕ P → Bool) where
  toFun xy k := Sum.elim (fun i => xy.1 i k) (fun i => xy.2 i k)
  invFun z := ((fun i k => z k (.inl i)), fun i k => z k (.inr i))
  left_inv _ := rfl
  right_inv z := by funext k i; cases i <;> rfl

set_option backward.isDefEq.respectTransparency false in
lemma sum_charge_eq (hn : 0 < n) (x y : P → Row n) :
    (∑ k, charge π (samplesEquiv n P (x, y) k)) =
      Real.sqrt n • partialSum π y x univ := by
  ext
  simp [charge, samplesEquiv, partialSum, inc, dot, ← sum_div]
  rw [sum_comm]
  cash

open EllipticRank.Inv.Palette in
lemma expect_sum_charge [DecidableEq P] (hn : 0 < n) (w : (S → ℝ) → ℝ) :
    𝔼 z : Fin n → P ⊕ P → Bool, w (∑ k, charge π (z k)) =
      𝔼 y : P → Row n, 𝔼 x, w (Real.sqrt n • partialSum π y x univ) := by
  calc
    _ = 𝔼 xy : (P → Row n) × (P → Row n), w (Real.sqrt n • partialSum π xy.2 xy.1 univ) := by
      symm
      exact Fintype.expect_equiv (samplesEquiv n P) _ _ (fun xy => by rw [sum_charge_eq π hn])
    _ = _ := by rw [expect_prod, expect_comm]

end Samples

end OAI.NumberTheory.BSD.Sep
