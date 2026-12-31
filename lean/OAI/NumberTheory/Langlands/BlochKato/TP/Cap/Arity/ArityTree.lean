module

public import OAI.NumberTheory.Langlands.BlochKato.TP.Cap.Basic
public import Mathlib.Algebra.Algebra.Operations
public import Mathlib.Data.Nat.Log

/-!
# Balanced tree of sections
Set up the section semiring and formal divisibility consequence of the quartic exchange
law. The exponent at the leaves only grows *linearly* in their number.
-/

@[expose] public section

noncomputable section

namespace OAI.NumberTheory.Langlands.BlochKato.TP.Cap

open ED ED.Torsion

namespace Arity

variable {X I : Type} [Quartic]

abbrev Space (X : Type) := Submodule K0 (X → K0)

def col (x : X → P) (i : Vec) (t : X) := coords (x t) i

def C (x : X → P) : Space X := Submodule.span K0 (Set.range (col x))

lemma col_mem (x : X → P) (i) : col x i ∈ C x := Submodule.subset_span ⟨_, rfl⟩

lemma C_zero : C (0 : X → P) = 1 := by
  apply le_antisymm
  · rw [C, Submodule.span_le]
    rintro _ ⟨i, rfl⟩
    exact Submodule.algebraMap_mem (coords 0 i)
  · obtain ⟨i, hi⟩ : ∃ i, coords 0 i ≠ 0 := Function.ne_iff.mp (coords_ne 0)
    have e : (coords 0 i)⁻¹ • col (0 : X → P) i = 1 := funext fun _ => inv_mul_cancel₀ hi
    rw [Submodule.one_le, ← e]
    exact Submodule.smul_mem _ _ (col_mem 0 i)

/-- With a little slack the spaces of sections are identical before and after exchanging
degree two on each input for degree one on each of the sum and difference. -/
def Exchange (X : Type) : Prop := ∀ x y : X → P,
  (C x * C y) ^ 4 = C (x + y) * C (x - y) * (C x * C y) ^ 2

lemma Exchange.powers (h : Exchange X) (x y : X → P) (d : ℕ) :
    (C x * C y) ^ (2 * d + 2) = (C (x + y) * C (x - y)) ^ d * (C x * C y) ^ 2 := by
  induction d with
  | zero => simp
  | succ d ih =>
    rw [show 2 * d.succ + 2 = 2 * d + 2 + 2 by omega, pow_add, ih,
      mul_assoc, ← pow_add, show 2 + 2 = 4 from rfl, h x y, ← mul_assoc, ← pow_succ]

lemma Exchange.dvd (h : Exchange X) (x y : X → P) (d : ℕ) :
    C (x + y) ^ d ∣ C x ^ (2 * d + 2) * C y ^ (2 * d + 2) := by
  rw [← mul_pow, h.powers, mul_pow _ _ d, mul_assoc]
  exact dvd_mul_right ..

lemma Exchange.tree (h : Exchange X) (x : I → X → P)
    (m : ℕ) (s : Finset I) (hs : s.card ≤ 2 ^ m) (d : ℕ) :
    C (∑ i ∈ s, x i) ^ d ∣ (∏ i ∈ s, C (x i)) ^ ((d + 2) * 2 ^ m) := by
  classical
  induction m generalizing s d with
  | zero =>
    rcases s.eq_empty_or_nonempty with rfl | hs'
    · simp [C_zero]
    rw [pow_zero] at hs
    obtain ⟨i, rfl⟩ := Finset.card_eq_one.mp (le_antisymm hs hs'.card_pos)
    simp only [Finset.sum_singleton, Finset.prod_singleton, pow_zero, mul_one]
    exact pow_dvd_pow _ (by omega)
  | succ m ih =>
    obtain ⟨t, ht, ht'⟩ := Finset.exists_subset_card_eq
      (show min (2 ^ m) s.card ≤ s.card by exact min_le_right ..)
    rw [pow_succ] at hs
    have hu : (s \ t).card ≤ 2 ^ m := by rw [Finset.card_sdiff_of_subset ht]; omega
    rw [← Finset.sum_sdiff ht, ← Finset.prod_sdiff ht, mul_pow,
      show (d + 2) * 2 ^ m.succ = (2 * d + 2 + 2) * 2 ^ m by rw [pow_succ]; ring]
    exact dvd_trans (h.dvd ..) (mul_dvd_mul (ih _ hu _) (ih _ (by omega) _))

lemma Exchange.total_dvd (h : Exchange X) [Fintype I] (x : I → X → P) :
    C (∑ i, x i) ∣ (∏ i, C (x i)) ^ (6 * Fintype.card I) := by
  rcases isEmpty_or_nonempty I with _ | _
  · simp [C_zero]
  have hn : 0 < Fintype.card I := Fintype.card_pos
  let m := Nat.clog 2 (Fintype.card I)
  have bound : 2 ^ m ≤ Fintype.card I * 2 := by
    cases hm : m with
    | zero => rw [pow_zero]; omega
    | succ k =>
      rw [pow_succ]
      apply Nat.mul_le_mul_right
      exact (Nat.pow_lt_of_lt_clog (show k < m by omega)).le
  have ht := h.tree x m .univ (by rw [Finset.card_univ]; exact Nat.le_pow_clog (by decide) _) 1
  rw [pow_one] at ht
  exact dvd_trans ht (pow_dvd_pow _ (by omega))

end Arity

end OAI.NumberTheory.Langlands.BlochKato.TP.Cap
