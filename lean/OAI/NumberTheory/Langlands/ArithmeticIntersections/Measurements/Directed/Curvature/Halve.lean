module

public import OAI.NumberTheory.Langlands.ArithmeticIntersections.Measurements.Directed.Curvature.Scheme.Code
import OAI.NumberTheory.Langlands.ArithmeticIntersections.Measurements.Directed.Curvature.Rank
import Mathlib.Tactic.Linarith
import Mathlib.Tactic.Positivity

/-!
# Rank-halving by signs

One round of the weighted splitting lemma (Paper 1 D:split). Instead of an explicit
Fourier sum we make the binary choices greedily. The update adds a signed translated copy
of the current residual, halving rank since complementary signs give operators
with zero product (also in characteristic two). Choose a
translation with low cost by averaging all translates (equivalent to choosing one more
coordinate of random binary labels).
-/

namespace OAI.NumberTheory.Langlands.ArithmeticIntersections.Measurements.Directed.Curvature

open Finset
open scoped symmDiff

variable {K : Type*} [Field K] {J : Type} [DecidableEq J]

private lemma sd_sub {I G H : Finset J} (hg : G ⊆ I) (hh : H ⊆ I) :
    G ∆ H ⊆ I := by
  intro x hx
  rcases Finset.mem_symmDiff.mp hx with h|h
  · exact hg h.1
  · exact hh h.1

private lemma total (u : J → ℝ) (I : Finset J) {G : Finset J} (hg : G ⊆ I) :
    ∑ H ∈ I.powerset, (G ∆ H).prod u = I.prod (fun j => 1 + u j) := by
  calc
    _ = ∑ H ∈ I.powerset, H.prod u := by
      refine sum_bij' (fun H _ => G ∆ H) (fun H _ => G ∆ H) ?_ ?_ ?_ ?_ (by simp)
      · exact fun _ hh => mem_powerset.mpr (sd_sub hg (mem_powerset.mp hh))
      · exact fun _ hh => mem_powerset.mpr (sd_sub hg (mem_powerset.mp hh))
      · exact fun _ _ => symmDiff_symmDiff_cancel_left ..
      · exact fun _ _ => symmDiff_symmDiff_cancel_left ..
    _ = _ := (prod_one_add (f := u) I).symm

private lemma pick (u : J → ℝ) (I : Finset J) (c : Scheme K J) (hc : ∀ i, c.mask i ⊆ I) :
    ∃ H ⊆ I, (I ∆ H).prod u + ∑ i, (c.mask i ∆ H).prod u ≤
      (Fintype.card c.idx + 1 : ℝ) * (I.prod (fun j => 1 + u j) / 2 ^ I.card) := by
  by_contra! hn
  have h := Finset.sum_lt_sum_of_nonempty
    (s := I.powerset) ⟨I, mem_powerset.mpr subset_rfl⟩ fun H hh => hn H (mem_powerset.mp hh)
  rw [sum_const, card_powerset, nsmul_eq_mul, sum_add_distrib, total u I subset_rfl, sum_comm] at h
  simp only [total u I (hc _), sum_const, card_univ, nsmul_eq_mul,
    Nat.cast_pow, Nat.cast_ofNat] at h
  rw [mul_left_comm, mul_div_cancel₀ _ (by positivity)] at h
  linarith

variable {X : Type} [Fintype X] [DecidableEq X]
  (S : Finset J → Matrix X X K) (hS : ∀ I H, S (I ∆ H) = S I * S H)
  (h0 : S ∅ = 1)
include hS h0

private lemma sign (c : Scheme K J) (I H : Finset J) :
    ∃ (a : K) (ha : a ^ 2 = 1), 2 * (S I - (c.step I H a ha).mat S).rank ≤ (S I - c.mat S).rank := by
  simp_rw [Scheme.resid_step S hS]
  set A := S I - c.mat S
  have hc : S H * A = A * S H := by
    rw [mul_sub, sub_mul, Scheme.mul_mat S hS, ← hS, ← hS, symmDiff_comm]
  have hp : S H * S H = 1 := by rw [← hS]; simpa using h0
  have h := rank_pm_le A (S H) hc hp
  rw [mul_add, mul_sub, mul_one] at h
  by_cases h' : 2 * (A + A * S H).rank ≤ A.rank
  · exact ⟨1, one_pow _, by rw [one_smul]; exact h'⟩
  · exact ⟨-1, by rw [neg_sq, one_pow], by rw [neg_smul, one_smul, ← sub_eq_add_neg]; omega⟩

public lemma halve (u : J → ℝ) (I : Finset J) (k : ℕ) :
    ∃ c : Scheme K J,
      Fintype.card c.idx + 1 = 2 ^ k ∧ (∀ i, c.mask i ⊆ I) ∧
      c.cost (fun H => H.prod u) ≤ (2 ^ k - 1) * (I.prod (fun j => 1 + u j) / 2 ^ I.card) ∧
      2 ^ k * (S I - c.mat S).rank ≤ Fintype.card X := by
  induction k with
  | zero =>
    refine ⟨.empty, ?_, (fun i => Empty.elim i), by simp, ?_⟩
    · change Fintype.card Empty + 1 = _
      simp
    · simpa using Matrix.rank_le_card_width (S I)
  | succ k ih =>
    obtain ⟨c, hcard, hm, hw, hr⟩ := ih
    obtain ⟨H, hh, hp⟩ := pick u I c hm
    obtain ⟨a, ha, hr'⟩ := sign S hS h0 c I H
    refine ⟨c.step I H a ha, ?_, ?_, ?_, ?_⟩
    · change Fintype.card (c.idx ⊕ Option c.idx) + 1 = _
      rw [Fintype.card_sum, Fintype.card_option, pow_succ, ← hcard]
      omega
    · rintro (i|(_|i))
      · exact hm i
      · exact sd_sub subset_rfl hh
      · exact sd_sub (hm i) hh
    · have : (Fintype.card c.idx + 1 : ℝ) = 2 ^ k := by exact_mod_cast hcard
      rw [this] at hp
      rw [Scheme.cost_step, pow_succ]
      exact (add_le_add hw hp).trans_eq (by ring)
    · rw [pow_succ, mul_assoc]
      exact (Nat.mul_le_mul_left _ hr').trans hr

end OAI.NumberTheory.Langlands.ArithmeticIntersections.Measurements.Directed.Curvature
