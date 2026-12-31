module

public import OAI.Geometry.Langlands.EF.Precision
public import Mathlib.Algebra.BigOperators.Ring.Finset
import OAI.Geometry.Langlands.EF.PrecisionLemmas
import Mathlib.Algebra.Order.BigOperators.Group.Finset
import Mathlib.Algebra.Order.Ring.Abs
import Mathlib.Algebra.Order.Ring.Cast
import Mathlib.Algebra.BigOperators.Fin

/-!
# Scalar expansion and clipping

For the one-step Fusion identity.
-/

@[expose] public section

noncomputable section

set_option autoImplicit false

namespace OAI.Geometry.Langlands.EF.Shrink

namespace Fuse

open Finset
open scoped Classical

variable {Q : Type} [Fintype Q]

/-- Dyadic expansion of an integer with integral tail in positive shift. -/
structure Expansion (x : ℤ) (v : Q → ℤ) (p n : Q → ℕ) : Prop where
  exactSum : (x : ℚ) = ∑ q, (2 : ℚ) ^ (p q - (n q : ℤ)) * v q
  tail (k : ℕ) : Grain k (∑ q with k < p q, (2 : ℚ) ^ (p q - (n q : ℤ)) * v q)

section Item

variable {I J : Type} {R : I → Type} [Fintype I] [Fintype J] [∀ i, Fintype (R i)]
  [DecidableEq I]

/-- Multilinear form. -/
def item (c : J → ℤ) (d : I → J → ℤ) : ℤ :=
  ∑ j, c j * ∏ i, d i j

/-- Multilinearity. -/
theorem item_sum (c : J → ℤ) (d : I → J → ℤ) (w : ∀ i, J → R i → ℤ)
    (a : ∀ i, R i → ℚ)
    (he : ∀ i j, (d i j : ℚ) = ∑ r, a i r * w i j r) :
    (item c d : ℚ) =
      ∑ q : ∀ i, R i, (∏ i, a i (q i)) * (item c (fun i j => w i j (q i)) : ℚ) := by
  unfold item
  push_cast
  simp_rw [he, Fintype.prod_sum, prod_mul_distrib, mul_sum]
  rw [sum_comm]
  exact sum_congr rfl fun _ _ => sum_congr rfl fun _ _ => mul_left_comm ..

omit [Fintype I] [DecidableEq I] in
theorem prod_two (s : Finset I) (f : I → ℤ) :
    ∏ i ∈ s, (2 : ℚ) ^ f i = (2 : ℚ) ^ (∑ i ∈ s, f i) := by
  induction s using Finset.induction_on with
  | empty => simp
  | @insert i s hi ih => rw [prod_insert hi, sum_insert hi, zpow_add₀ (by decide), ih]

/-- Simultaneous expansion. The per-factor expansions are assumed to have integral
parts when grouped by positive shift and rescaled. -/
theorem item_expansion (c : J → ℤ) (d : I → J → ℤ) (w : ∀ i, J → R i → ℤ)
    (p n : ∀ i, R i → ℕ)
    (he : ∀ i j, (d i j : ℚ) =
      ∑ r, (2 : ℚ) ^ (p i r - (n i r : ℤ)) * w i j r)
    (hi : ∀ i j (P : ℕ), ∃ z : ℤ, (z : ℚ) =
      ∑ r, if p i r = P then (2 : ℚ) ^ (-(n i r : ℤ)) * w i j r else 0) :
    Expansion (item c d) (fun q : ∀ i, R i => item c (fun i j => w i j (q i)))
      (fun q => ∑ i, p i (q i)) (fun q => ∑ i, n i (q i)) := by
  constructor
  · refine (item_sum c d w (fun i r => (2 : ℚ) ^ (p i r - (n i r : ℤ))) he).trans ?_
    simp_rw [prod_two, sum_sub_distrib, Nat.cast_sum]
  · intro k
    -- Group by the full vector of positive shifts.
    let pp (q : ∀ i, R i) : I → ℕ := fun i => p i (q i)
    let t := (univ.image pp).filter (fun P => k < ∑ i, P i)
    have hf : univ.filter (fun q : ∀ i, R i => k < ∑ i, p i (q i)) =
        univ.filter (fun q => pp q ∈ t) := by
      ext q
      simp [t, pp]
    rw [hf, ← sum_fiberwise_eq_sum_filter]
    refine Grain.sum fun P hP => ?_
    refine Grain.mono (p := ↑(∑ i, P i)) ?_ (by exact_mod_cast (mem_filter.mp hP).2.le)
    choose z hz using fun i j => hi i j (P i)
    let a (i) (r) := if p i r = P i then (2 : ℚ) ^ (-(n i r : ℤ)) else 0
    have hz' i j : (z i j : ℚ) = ∑ r, a i r * w i j r := by
      simp [a, hz]
    refine ⟨item c z, ?_⟩
    rw [item_sum _ _ _ _ hz', mul_sum, sum_filter]
    refine sum_congr rfl fun q _ => ?_
    simp only [a, prod_ite_zero, prod_two, sum_neg_distrib, mem_univ, forall_const]
    simp only [show (∀ i, p i (q i) = P i) ↔ pp q = P from funext_iff.symm]
    split
    · subst P
      rw [← mul_assoc, ← zpow_add₀ (by decide), sub_eq_add_neg]
      push_cast
      rfl
    · rw [zero_mul, mul_zero]

end Item

variable {x : ℤ} {v : Q → ℤ} {p n : Q → ℕ} {B : ℕ}

theorem abs_scale {j t : ℤ} (h : |x| ≤ 2 ^ B) (hj : j + B ≤ t) :
    |(2 : ℚ) ^ j * x| ≤ (2 : ℚ) ^ t := by
  have h' : |(x:ℚ)| ≤ (2 : ℚ) ^ (B : ℤ) := by
    rw [zpow_natCast]
    exact_mod_cast h
  refine le_trans ?_ (zpow_le_zpow_right₀ (by decide) hj)
  rw [abs_mul, abs_of_nonneg (zpow_nonneg (by decide) _), zpow_add₀ (by decide)]
  exact mul_le_mul_of_nonneg_left h' (zpow_nonneg (by decide) _)

/-- Clip a dyadic expansion at precision `B`. Extra initial shift `j` may be arbitrary;
if too large the whole expansion may be dropped. -/
theorem Expansion.clip (e : Expansion x v p n) (j : ℤ)
    (hx : |x| ≤ 2 ^ B) (hv : ∀ q, |v q| ≤ 2 ^ B)
    (hc : Fintype.card Q ≤ 2 ^ B) :
    Noise B ((2 : ℚ) ^ j * x -
      ∑ q, if |j| ≤ 2 * (B : ℤ) ∧ p q ≤ 3 * B ∧ n q ≤ 8 * B then
        (2 : ℚ) ^ (j + p q - n q) * v q else 0) := by
  by_cases hj : |j| ≤ 2 * (B : ℤ)
  swap
  · simp only [hj, false_and, ↓reduceIte, sum_const_zero, sub_zero]
    rw [abs_le] at hj
    by_cases hj' : (B : ℤ) ≤ j
    · exact .of_high (Grain.mono (p := j) ⟨x, rfl⟩ hj')
    · exact .of_low (abs_scale hx (by omega))
  simp only [hj, true_and]
  rw [abs_le] at hj
  -- Subtract the high tail.
  refine ⟨_, ((Grain.pow_two j).mul (e.tail (3 * B))).mono (by omega), ?_⟩
  let term q := (2 : ℚ) ^ (j + p q - n q) * v q
  have ht q : (2 : ℚ) ^ j * ((2 : ℚ) ^ (p q - (n q : ℤ)) * v q) = term q := by
    rw [← mul_assoc, ← zpow_add₀ (by decide), ← add_sub_assoc]
  rw [e.exactSum, mul_sum, mul_sum]
  simp_rw [ht]
  rw [sum_filter, ← sum_sub_distrib, ← sum_sub_distrib]
  refine (abs_sum_le_sum_abs ..).trans ?_
  calc
    _ ≤ ∑ _q : Q, (2 : ℚ) ^ (-2 * (B : ℤ)) := by
      refine sum_le_sum fun q _ => ?_
      have hz := zpow_nonneg (by decide : (0:ℚ) ≤ 2) (-2 * (B : ℤ))
      by_cases hp : p q ≤ 3 * B
      · simp only [hp, true_and, ite_eq_right (not_lt_of_ge hp), sub_zero]
        split
        · simpa [term] using hz
        · rw [sub_zero]
          exact abs_scale (hv _) (by omega)
      · simp only [hp, false_and, ↓reduceIte, ite_eq_left (lt_of_not_ge hp),
          sub_zero, sub_self, abs_zero]
        exact hz
    _ ≤ _ := by
      rw [sum_const, card_univ, nsmul_eq_mul]
      rw [show -(B : ℤ) = (B : ℤ) + -2 * B by omega, zpow_add₀ (by decide), zpow_natCast]
      exact mul_le_mul_of_nonneg_right (by exact_mod_cast hc) (zpow_nonneg (by decide) _)

/-- Signed binary digits via truncating halves. -/
def halve (z : ℤ) : ℤ := if z < 0 then (z+1)/2 else z/2

def digit (z : ℤ) : ℕ → ℤ
  | 0 => z - 2 * halve z
  | i+1 => digit (halve z) i

theorem digit_ternary (i : ℕ) : |digit x i| ≤ 1 := by
  induction i generalizing x with
  | zero =>
    rw [digit, abs_le, halve]
    split <;> omega
  | succ i ih => rw [digit]; exact ih

theorem vanish {i : ℕ} (h : |x| < 2 ^ i) : digit x i = 0 := by
  induction i generalizing x with
  | zero =>
    rw [pow_zero, abs_lt] at h
    obtain rfl : x = 0 := by omega
    simp [digit, halve]
  | succ i ih =>
    rw [digit]
    apply ih
    rw [pow_succ, abs_lt] at h
    rw [abs_lt, halve]
    split <;> omega

theorem eq_sum {D : ℕ} (h : |x| < 2 ^ D) :
    x = ∑ i : Fin D, 2 ^ i.val * digit x i := by
  induction D generalizing x with
  | zero =>
    rw [pow_zero, abs_lt] at h
    rw [sum_of_isEmpty]
    omega
  | succ D ih =>
    rw [Fin.sum_univ_succ]
    simp only [Fin.val_zero, Fin.val_succ, digit, pow_zero, one_mul, pow_succ',
      mul_assoc, ← mul_sum]
    rw [← ih, sub_add_cancel]
    rw [pow_succ, abs_lt] at h
    rw [abs_lt, halve]
    split <;> omega

/-- Exact expansion into ternary tables. Using uniform digit range `0..D`,
but imposing cutoff on the sum (independent of the specific heights). -/
theorem sum_digit {I J : Type} [Fintype I] [DecidableEq I] [Fintype J]
    (d : I → J → ℤ) {h : I → ℕ} {D : ℕ}
    (hd : ∀ i j, |d i j| ≤ 2 ^ h i)
    (hD : ∀ i, h i ≤ D)
    (hB : ∑ i, h i ≤ B) (e : ℤ) :
    (2 : ℚ) ^ e * ((∑ j, ∏ i, d i j : ℤ) : ℚ) =
      ∑ f : I → Fin (D+1), if ∑ i, (f i).val ≤ B then
        (2 : ℚ) ^ (e + ↑(∑ i, (f i).val)) *
          ((∑ j, ∏ i, digit (d i j) (f i) : ℤ) : ℚ) else 0 := by
  have E i j : (d i j : ℚ) =
      ∑ n : Fin (D+1), (2 : ℚ) ^ (n.val : ℤ) * digit (d i j) n := by
    have hlt := pow_lt_pow_right₀ (by decide : (1:ℤ) < 2)
      (Nat.lt_succ_of_le (hD i))
    simp only [zpow_natCast]
    exact_mod_cast eq_sum ((hd i j).trans_lt hlt)
  have eq := item_sum (fun _ => 1) d (fun i j (n : Fin (D+1)) => digit (d i j) n)
    (fun _ n => (2 : ℚ) ^ (n.val : ℤ)) E
  simp only [item, one_mul, prod_two, ← Nat.cast_sum] at eq
  rw [eq, mul_sum]
  refine sum_congr rfl fun f _ => ?_
  split
  · rw [zpow_add₀ (by decide), mul_assoc]
  · rename_i hbig
    obtain ⟨i, hi⟩ : ∃ i, h i < (f i).val := by
      by_contra! h
      exact hbig ((sum_le_sum (fun i _ => h i)).trans hB)
    have hz j : digit (d i j) (f i) = 0 :=
      vanish ((hd i j).trans_lt (pow_lt_pow_right₀ (by decide) hi))
    rw [Finset.sum_eq_zero (fun j _ => prod_eq_zero (mem_univ i) (hz j)),
      Int.cast_zero, mul_zero, mul_zero]

end Fuse

end OAI.Geometry.Langlands.EF.Shrink
