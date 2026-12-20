module

public import OAI.NumberTheory.BSD.RADCOM.C05.Law.AvgLimits
public import Mathlib.Data.Nat.Factorial.Basic
public import Mathlib.Algebra.BigOperators.Group.Finset.Powerset
import Mathlib.Data.Nat.Choose.Sum
import Mathlib.Tactic.Ring

/-!
# Polarization of moments
-/

public section

namespace OAI.NumberTheory.BSD.RADCOM.C05
open Filter Topology

variable {ι : Type*}

private noncomputable def polar (s : Finset ι) (x : ι → ℝ) (n : ℕ) : ℝ :=
  ∑ t ∈ s.powerset, (-1 : ℝ) ^ (s.card - t.card) * (∑ i ∈ t, x i) ^ n

private theorem polar_insert [DecidableEq ι] {s : Finset ι} {j : ι}
    (hj : j ∉ s) (x : ι → ℝ) (n : ℕ) :
    polar (insert j s) x n = ∑ k ∈ Finset.range n,
      polar s x k * (x j) ^ (n-k) * n.choose k := by
  unfold polar
  simp only [Finset.sum_mul]
  conv => rhs; rw [Finset.sum_comm]
  rw [Finset.sum_powerset_insert hj, ← Finset.sum_add_distrib]
  refine Finset.sum_congr rfl fun t ht => ?_
  have sub := Finset.mem_powerset.mp ht
  have le := Finset.card_le_card sub
  have hj' : j ∉ t := fun hm => hj (sub hm)
  rw [Finset.card_insert_of_notMem hj, Finset.card_insert_of_notMem hj',
    Finset.sum_insert hj', show s.card+1-t.card = s.card-t.card+1 by omega,
    Nat.add_sub_add_right, pow_succ, add_comm (x j), add_pow,
    Finset.sum_range_succ, Nat.choose_self, Nat.cast_one,
    Nat.sub_self, pow_zero, mul_one, mul_one]
  simp only [mul_assoc, ← Finset.mul_sum]
  ring

private theorem polar_low (s : Finset ι) (x : ι → ℝ) {n} (h : n < s.card) :
    polar s x n = 0 := by
  classical
  induction s using Finset.induction_on generalizing n with
  | empty => simp at h
  | insert j s hj ih =>
    rw [Finset.card_insert_of_notMem hj] at h
    rw [polar_insert hj]
    refine Finset.sum_eq_zero fun k hk => ?_
    rw [ih ((Finset.mem_range.mp hk).trans_le (Nat.lt_succ_iff.mp h)), zero_mul, zero_mul]

theorem polar_product (s : Finset ι) (x : ι → ℝ) :
    ∑ t ∈ s.powerset, (-1 : ℝ) ^ (s.card - t.card) * (∑ i ∈ t, x i) ^ s.card =
    s.card.factorial * ∏ i ∈ s, x i := by
  classical
  change polar s x _ = _
  induction s using Finset.induction_on with
  | empty => simp [polar]
  | insert j s hj ih =>
    rw [Finset.card_insert_of_notMem hj, polar_insert hj, Finset.sum_range_succ,
      Nat.choose_succ_self_right, Nat.add_sub_cancel_left, pow_one, ih,
      Finset.prod_insert hj, Nat.factorial_succ, Nat.cast_mul]
    rw [Finset.sum_eq_zero, zero_add]
    · ring
    intro k hk
    rw [polar_low _ _ (Finset.mem_range.mp hk), zero_mul, zero_mul]

namespace Deck

theorem polar_avg (D : Deck) (s : Finset ι) (f : ι → D.α → ℝ) :
    ∑ t ∈ s.powerset, (-1 : ℝ) ^ (s.card - t.card) *
      D.avg (fun a => (∑ i ∈ t, f i a) ^ s.card) =
    s.card.factorial * D.avg (fun a => ∏ i ∈ s, f i a) := by
  simp only [← avg_const_mul, ← avg_sum]
  exact avg_congr _ fun a => polar_product s (fun i => f i a)

theorem prod_limit {κ : Type*} {l : Filter κ} {D E : κ → Deck} {s : Finset ι}
    {f : ∀ k, ι → (D k).α → ℝ} {g : ∀ k, ι → (E k).α → ℝ}
    (h : ∀ t ⊆ s, Tendsto (fun k =>
      (E k).avg (fun b => (∑ i ∈ t, g k i b) ^ s.card) -
      (D k).avg (fun a => (∑ i ∈ t, f k i a) ^ s.card)) l (𝓝 0)) :
    Tendsto (fun k =>
      (E k).avg (fun b => ∏ i ∈ s, g k i b) -
      (D k).avg (fun a => ∏ i ∈ s, f k i a)) l (𝓝 0) := by
  have lim := (tendsto_finsetSum s.powerset fun t ht =>
    (h t (Finset.mem_powerset.mp ht)).const_mul ((-1 : ℝ) ^ (s.card - t.card))).div_const
      (s.card.factorial : ℝ)
  simp only [mul_zero, Finset.sum_const_zero, zero_div] at lim
  apply lim.congr
  intro k
  simp only [mul_sub, Finset.sum_sub_distrib]
  rw [polar_avg, polar_avg, ← mul_sub, mul_div_cancel_left₀]
  exact_mod_cast s.card.factorial_ne_zero

end Deck
end OAI.NumberTheory.BSD.RADCOM.C05
