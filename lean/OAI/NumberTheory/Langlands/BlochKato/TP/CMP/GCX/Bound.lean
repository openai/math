module

public import Mathlib.GroupTheory.FiniteAbelian.Basic

/-! # Bounded torsion -/

set_option autoImplicit false

@[expose] public section
noncomputable section

namespace OAI.NumberTheory.Langlands.BlochKato.TP.CMP.GCX

open Function

def Bound (A : Type*) [AddCommGroup A] : Prop :=
  ∃ n : ℕ, n ≠ 0 ∧ ∀ a : A, n • a = 0

namespace Bound

variable {A B : Type*} [AddCommGroup A] [AddCommGroup B]

theorem finite [Finite A] : Bound A :=
  ⟨Nat.card A, Nat.card_pos.ne', fun _ => card_nsmul_eq_zero'⟩

theorem of_injective (h : Bound B) (f : A →+ B) (hi : Injective f) : Bound A := by
  obtain ⟨n, hn, h⟩ := h
  exact ⟨n, hn, fun a => hi (by simp [h])⟩

theorem of_surjective (h : Bound A) (f : A →+ B) (hs : Surjective f) : Bound B := by
  obtain ⟨n, hn, h⟩ := h
  refine ⟨n, hn, fun b => ?_⟩
  obtain ⟨a,rfl⟩ := hs b
  rw [← map_nsmul, h, map_zero]

theorem prod (h : Bound A) (k : Bound B) : Bound (A × B) := by
  obtain ⟨n, hn, h⟩ := h
  obtain ⟨m, hm, k⟩ := k
  refine ⟨n*m, mul_ne_zero hn hm, fun x => Prod.ext ?_ ?_⟩
  · simp [mul_comm n, mul_smul, h]
  · simp [mul_smul, k]

theorem subgroup (h : Bound A) (S : AddSubgroup A) : Bound S :=
  h.of_injective S.subtype Subtype.val_injective

theorem torsion (h : Bound A) : IsAddTorsion A := by
  obtain ⟨n, hn, h⟩ := h
  exact fun a => isOfFinAddOrder_iff_nsmul_eq_zero.mpr ⟨n, Nat.pos_of_ne_zero hn, h a⟩

/-- Restrict a surjection to a finite subgroup. -/
theorem cover (h : Bound A) [Finite B] (f : A →+ B) (hs : Surjective f) :
    ∃ S : AddSubgroup A, Finite S ∧ Surjective (f.comp S.subtype) := by
  choose g hg using hs
  exact ⟨AddSubgroup.closure (Set.range g),
    AddCommGroup.finite_of_fg_isAddTorsion _ (h.subgroup _).torsion,
    fun b => ⟨⟨_, AddSubgroup.subset_closure (Set.mem_range_self b)⟩, hg b⟩⟩

end Bound

end OAI.NumberTheory.Langlands.BlochKato.TP.CMP.GCX
