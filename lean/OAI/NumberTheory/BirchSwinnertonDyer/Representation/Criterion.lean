module

public import OAI.NumberTheory.BirchSwinnertonDyer.RepBasic
public import Mathlib.RepresentationTheory.Character
import Mathlib.RepresentationTheory.Maschke

/-!
# Character criterion for irreducibility
-/

public section

namespace OAI.NumberTheory.BirchSwinnertonDyer

open Module
open scoped RepNotation MonoidAlgebra

namespace Representation
open _root_.Representation

private theorem simple_of_semisimple_end_dim_one
    {k A V : Type*} [Field k] [Ring A] [Algebra k A]
    [AddCommGroup V] [Module k V] [Module A V] [IsScalarTower k A V]
    [IsSemisimpleModule A V] (h : finrank k (Module.End A V) = 1) :
    IsSimpleModule A V := by
  cases subsingleton_or_nontrivial V
  · rw [finrank_zero_of_subsingleton] at h
    contradiction
  rw [isSimpleModule_iff]
  constructor
  intro p
  obtain ⟨q, hpq⟩ := exists_isCompl p
  obtain ⟨c, hc⟩ :=
    (finrank_eq_one_iff_of_nonzero' 1 one_ne_zero).mp h (p.projection q hpq)
  rw [← Submodule.range_projection hpq, ← hc]
  by_cases hc0 : c = 0
  · left; simp [hc0]
  · right
    rw [LinearMap.range_eq_top]
    intro v
    exact ⟨c⁻¹ • v, by simp [hc0]⟩

variable {k G V : Type*} [Field k] [Group G] [AddCommGroup V] [Module k V]
    (ρ : Representation k G V)

/-- Converse Schur lemma for finite groups in the nonmodular case. -/
theorem irreducible_of_finrank_intertwiningMap_self
    [Finite G] [NeZero (Nat.card G : k)] (h : finrank k (ρ →ᵣ ρ) = 1) :
    ρ.IsIrreducible := by
  rw [irreducible_iff_isSimpleModule_asModule]
  apply simple_of_semisimple_end_dim_one (k := k)
  exact (IntertwiningMap.equivLinearMapAsModule ρ ρ).symm.finrank_eq.trans h

section CharZero

variable [CharZero k] [FiniteDimensional k V]

theorem character_hom_dim {W : Type*} [AddCommGroup W] [Module k W]
    [FiniteDimensional k W] [Fintype G] (σ : Representation k G W) :
    (Nat.card G : k)⁻¹ * ∑ g, σ.character g * ρ.character g⁻¹ =
      finrank k (ρ →ᵣ σ) := by
  let : Invertible (Nat.card G : k) := invertibleOfNonzero (NeZero.ne _)
  exact card_inv_mul_sum_char_mul_char_eq_finrank _ _

theorem character_invariants_dim [Fintype G] :
    (Nat.card G : k)⁻¹ * ∑ g, ρ.character g =
      finrank k ρ.invariants := by
  let : Invertible (Nat.card G : k) := invertibleOfNonzero (NeZero.ne _)
  exact card_inv_mul_sum_char_eq_finrank _

variable [IsAlgClosed k]

/-- Character criterion for irreducibility. -/
theorem irreducible_iff [Fintype G] :
    ρ.IsIrreducible ↔
      (Nat.card G : k)⁻¹ * ∑ g, ρ.character g * ρ.character g⁻¹ = 1 := by
  rw [character_hom_dim]
  norm_cast
  exact ⟨fun h => IsIrreducible.finrank_intertwiningMap_self ρ,
    irreducible_of_finrank_intertwiningMap_self ρ⟩

variable [Finite G]

theorem dual_irreducible_iff :
    ρ.dual.IsIrreducible ↔ ρ.IsIrreducible := by
  let := Fintype.ofFinite G
  simp_rw [irreducible_iff, char_dual, inv_inv]
  simp [mul_comm]

theorem irreducible_of_character_eq {W : Type*} [AddCommGroup W] [Module k W]
    [FiniteDimensional k W] {σ : Representation k G W}
    (h : σ.IsIrreducible) (h' : ρ.character = σ.character) : ρ.IsIrreducible := by
  let := Fintype.ofFinite G
  rw [irreducible_iff, h']
  exact (irreducible_iff σ).mp h

end CharZero

@[simp] lemma character_line (χ : G →* k) (g : G) : (line χ).character g = χ g := by
  have : line χ g = χ g • (1 : Module.End k k) := rfl
  simp [character, this, LinearMap.trace_one]

theorem line_irreducible [IsAlgClosed k] [CharZero k] [Finite G] (χ : G →* k) :
    (line χ).IsIrreducible := by
  let := Fintype.ofFinite G
  rw [irreducible_iff]
  simp_rw [character_line, ← map_mul, mul_inv_cancel, map_one]
  simp [← Nat.card_eq_fintype_card, NeZero.ne]

end Representation

end OAI.NumberTheory.BirchSwinnertonDyer
