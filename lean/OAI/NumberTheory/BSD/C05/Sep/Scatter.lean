module

public import OAI.NumberTheory.BSD.C05.Sep.Packing
public import OAI.NumberTheory.BSD.C05.Sep.Pairing

import Mathlib.Algebra.BigOperators.Field
import OAI.NumberTheory.EllipticRank.Inv.Quote.Expect
import OAI.NumberTheory.RankCircuits.Cash

/-!
# Separation by random sign vectors

A uniform positive fraction of assignments to the second bank
ensure large enough conditional variances to run a Sudakov
argument simultaneously on all permutation rows.

Indeed the routing code gives, at each position, a small set of
possible outputs. Two *different* outputs there ought to have
sign vectors differing in at least n/8 coordinates. Weight an
exceptionally close pair by (5/4)^n / 5^(number of disagreements);
this is ≥ 1, but has expectation (3/4)^n for any pair of different
output positions. Sum errors over all positions and local codes.
-/

public section
noncomputable section

namespace OAI.NumberTheory.BSD.Sep
open Finset
open scoped BigOperators Classical

variable {S P A : Type} [Fintype P]

@[expose]
def Scatters {n : ℕ} (π : S → Equiv.Perm P) (y : P → Row n) : Prop :=
  ∀ ⦃s t : S⦄, s ≠ t →
    1 / 100 ≤ ∑ ik, (direction π y ik s - direction π y ik t)^2

namespace Scatter

variable {n : ℕ}

private def mismatch (x z : Row n) : ℝ :=
  ∑ k, (sign (x k) - sign (z k))^2

private def weight (x z : Row n) : ℝ :=
  (5/4)^n / 5^(differences x z).card

private lemma weight_nonneg (x z : Row n) : 0 ≤ weight x z := by
  unfold weight; positivity

private lemma mismatch_eq (x z : Row n) :
    mismatch x z = 4 * (differences x z).card := by
  have h (a b : Bool) : (sign a - sign b)^2 = if a ≠ b then 4 else 0 := by
    cases a <;> cases b <;> norm_num
  simp only [mismatch, h, ← sum_filter, sum_const, nsmul_eq_mul]
  rw [mul_comm]
  congr 3
  ext
  simp

private lemma mismatch_lower (x z : Row n) :
    n ≤ 2 * mismatch x z + n * weight x z := by
  rw [mismatch_eq]
  rcases le_total n (8 * (differences x z).card) with h|h
  · cash [weight_nonneg x z]
  · have : 1 ≤ weight x z := by
      rw [weight, le_div_iff₀ (by positivity), one_mul]
      exact le_trans
        (pow_le_pow_left₀ (by norm_num) (show (5 : ℝ) ≤ (5/4)^8 by norm_num) _)
        (by rw [← pow_mul]; exact pow_le_pow_right₀ (by norm_num) h)
    cash

private lemma weight_mean (z : Row n) :
    𝔼 x, weight x z = (3/4)^n := by
  let f (k : Fin n) (a : Bool) : ℝ := (5/4) / (if a ≠ z k then 5 else 1)
  have hp (x : Row n) : weight x z = ∏ k, f k (x k) := by
    have hd : differences x z = univ.filter (fun k => x k ≠ z k) := by ext; simp
    unfold weight f
    rw [prod_div_distrib, ← prod_filter]
    simp [hd, div_pow]
  have hf (k : Fin n) : ∑ a, f k a = 3/2 := by
    cases h : z k <;> norm_num [f, h]
  simp_rw [hp]
  rw [Fintype.expect_eq_sum_div_card, ← Fintype.prod_sum f]
  simp_rw [hf]
  simp only [prod_const, card_univ, Row, Fintype.card_fun, Fintype.card_fin,
    Fintype.card_bool, Nat.cast_pow, Nat.cast_ofNat]
  rw [← div_pow]
  norm_num

section

private def error (y : P → Row n) (j j' : P) : ℝ :=
  if j = j' then 0 else weight (y j) (y j')

omit [Fintype P] in
private lemma error_nonneg (y : P → Row n) (j j' : P) : 0 ≤ error y j j' := by
  unfold error
  split
  · exact le_rfl
  · exact weight_nonneg _ _

open EllipticRank.Inv.Palette in
private lemma error_mean [DecidableEq P] (n : ℕ) (j j' : P) :
    𝔼 y : P → Row n, error y j j' ≤ (3/4)^n := by
  by_cases h : j = j'
  · subst j'
    simp [error]
    positivity
  · rw [expect_update _ j]
    simp [error, h, Function.update_of_ne (Ne.symm h), weight_mean]

end

local notation "r" => Fintype.card P

variable [Fintype A] (R : Routing S P A)

private def budget (y : P → Row n) (i : P) : ℝ :=
  ∑ a, ∑ b, error y (R.decode i a) (R.decode i b)

private lemma budget_nonneg (y : P → Row n) (i : P) : 0 ≤ budget R y i :=
  sum_nonneg fun _ _ => sum_nonneg fun _ _ => error_nonneg ..

private lemma budget_mean [DecidableEq P] (n : ℕ) (i : P) :
    𝔼 y : P → Row n, budget R y i ≤ (Fintype.card A : ℝ)^2 * (3/4)^n := by
  simp only [budget, expect_sum_comm]
  refine (sum_le_sum fun _ _ => sum_le_sum fun _ _ => error_mean n _ _).trans ?_
  simp [sq, mul_assoc]

private lemma error_le_budget (y : P → Row n) (i : P) (s t : S) :
    error y (R.σ s i) (R.σ t i) ≤ budget R y i := by
  rw [← R.read, ← R.read t]
  refine le_trans ?_ (single_le_sum (fun _ _ => sum_nonneg (fun _ _ => error_nonneg ..))
    (mem_univ (R.symbol s i)))
  exact single_le_sum (fun _ _ => error_nonneg ..) (mem_univ (R.symbol t i))

private lemma lower (y : P → Row n) (s t : S) :
    (differences (R.σ s) (R.σ t)).card * (n : ℝ) ≤
      2 * (∑ i, mismatch (y (R.σ s i)) (y (R.σ t i))) +
        n * ∑ i, budget R y i := by
  rw [← nsmul_eq_mul, ← sum_const, mul_sum, mul_sum, ← sum_add_distrib]
  refine (sum_le_sum ?_).trans (sum_le_sum_of_subset_of_nonneg (subset_univ _) ?_)
  · intro i hi
    have h := error_le_budget R y i s t
    rw [error, ite_eq_right ((mem_differences ..).mp hi)] at h
    exact (mismatch_lower _ _).trans
      (add_le_add le_rfl (mul_le_mul_of_nonneg_left h (by positivity)))
  · intro i _ _
    have := budget_nonneg R y i
    rw [mismatch_eq]
    positivity

private lemma scatters [Nonempty P] (hn : 0 < n)
    (y : P → Row n) (h : ∑ i, budget R y i ≤ (r : ℝ) / 16) :
    Scatters R.σ y := by
  intro s t hst
  have hr := @Fintype.card_pos P _ _
  simp only [direction, ← sub_div, div_pow, Real.sq_sqrt (by positivity : (0:ℝ) ≤ n),
    Real.sq_sqrt (by positivity : (0:ℝ) ≤ r), ← sum_div, Fintype.sum_prod_type]
  change _ ≤ (∑ i, mismatch (y (R.σ s i)) (y (R.σ t i))) / n / r
  cash [lower R y s t, R.separated hst]

private lemma tiny {m : ℕ} (hc : Fintype.card A = 2 ^ (8*m))
    (hn : 4*(16*m + 5) ≤ n) :
    (Fintype.card A : ℝ)^2 * (3/4)^n ≤ 1/32 := by
  rw [hc, Nat.cast_pow, Nat.cast_ofNat, ← pow_mul,
    show 8*m*2 = 16*m by omega]
  calc
    _ ≤ 2 ^ (16*m) * (1/2 : ℝ) ^ (16*m + 5) := by
      apply mul_le_mul_of_nonneg_left _ (by positivity)
      refine (pow_le_pow_of_le_one (by norm_num) (by norm_num) hn).trans ?_
      rw [pow_mul]
      exact pow_le_pow_left₀ (by norm_num) (by norm_num) _
    _ = _ := by
      rw [pow_add, ← mul_assoc, ← mul_pow]
      norm_num

lemma frequent [Nonempty P] [DecidableEq P] {m : ℕ} (hc : Fintype.card A = 2 ^ (8*m))
    (hn : 4*(16*m + 5) ≤ n) :
    (1/2 : ℝ) ≤ 𝔼 y : P → Row n, if Scatters R.σ y then (1:ℝ) else 0 := by
  have hr : (0:ℝ) < r := Nat.cast_pos.mpr Fintype.card_pos
  have hb : 𝔼 y : P → Row n, ∑ i, budget R y i ≤ r * (1/32 : ℝ) := by
    rw [expect_sum_comm]
    exact (sum_le_sum (fun i _ => (budget_mean R n i).trans (tiny hc hn))).trans (by simp)
  calc
    _ ≤ 𝔼 y : P → Row n, (1 - (∑ i, budget R y i) / (r / 16 : ℝ)) := by
      rw [expect_sub_distrib, Fintype.expect_const, ← expect_div]
      cash only [hb, hr]
    _ ≤ _ := by
      refine expect_le_expect (fun y _ => ?_)
      split
      · exact sub_le_self _ (div_nonneg (sum_nonneg (fun i _ => budget_nonneg R y i))
          (by positivity))
      · next h =>
          have := mt (scatters R (by omega) y) h
          cash only [this, hr]

lemma lower_mean [Nonempty P] [DecidableEq P] {m : ℕ} (hc : Fintype.card A = 2 ^ (8*m))
    (hn : 4*(16*m + 5) ≤ n) {f : (P → Row n) → ℝ} {c : ℝ} (hc' : 0 ≤ c)
    (hf : ∀ y, 0 ≤ f y) (hlow : ∀ y, Scatters R.σ y → c ≤ f y) :
    c / 2 ≤ 𝔼 y, f y := by
  rw [show c/2 = c*(1/2) by ring]
  refine (mul_le_mul_of_nonneg_left (frequent R hc hn) hc').trans ?_
  rw [mul_expect]
  apply expect_le_expect
  intro y _
  split
  · rw [mul_one]; exact hlow y ‹_›
  · rw [mul_zero]; exact hf y

end Scatter
end OAI.NumberTheory.BSD.Sep
