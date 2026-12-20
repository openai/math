module
public import Mathlib.Algebra.BigOperators.Group.Finset.Basic
public import Mathlib.Data.Set.Finite.Basic
public import Mathlib.Algebra.Module.NatInt

/-! Sets with prescribed sum, for choosing divisors supported on torsion. -/

@[expose] public section

namespace OAI.NumberTheory.BSD.RADCOM

open Finset

theorem exists_finset_sum_disjoint {G : Type*} [AddCommGroup G] [Infinite G]
    (h2 : ∀ c : G, Set.Finite {x : G | (2 : ℤ) • x = c})
    (a : G) (d : ℕ) (hd : 2 ≤ d) (D : Finset G) :
    ∃ S : Finset G, S.card = d ∧ Disjoint S D ∧ ∑ x ∈ S, x = a := by
  classical
  induction d, hd using Nat.le_induction generalizing a D with
  | base =>
    obtain ⟨x,hx⟩ := (((finite_toSet D).union ((finite_toSet D).image (a - ·))).union
      (h2 a)).exists_notMem
    have hxD : x ∉ D := fun h => hx (.inl (.inl h))
    have hyD : a - x ∉ D := fun h => hx (.inl (.inr ⟨_, h, sub_sub_cancel ..⟩))
    have hxy : x ≠ a - x := by
      intro he
      apply hx
      right
      change (2 : ℤ) • x = a
      rw [two_smul]
      exact (eq_sub_iff_add_eq).mp he
    exact ⟨{x,a-x}, by simp [hxy], by simp [hxD, hyD], by simp [hxy]⟩
  | succ d _ ih =>
    obtain ⟨x,hx⟩ := Infinite.exists_notMem_finset D
    obtain ⟨S,hS,hD,ha⟩ := ih (a-x) (insert x D)
    rw [disjoint_insert_right] at hD
    exact ⟨insert x S, by simp [hD.1,hS], disjoint_insert_left.mpr ⟨hx,hD.2⟩, by simp [hD.1,ha]⟩

end OAI.NumberTheory.BSD.RADCOM
