module

public import OAI.NumberTheory.Langlands.CFT.CohomologyCyclic
public import OAI.NumberTheory.Langlands.CFT.Invariant

/-! Surjectivity of symbol for faithful character. -/

@[expose] public section
noncomputable section

namespace OAI.NumberTheory.Langlands.CFT

open Function

variable {G A : Type} [Group G] [Finite G] [CommGroup A]
  {χ : G →* Multiplicative QZ} (ρ : Act G A)

theorem IsInvariant.generates {n : ℕ} (h : IsInvariant n χ) (hn : n ≠ 0) :
    Generates (invGen n χ) :=
  fun g => mem_powers_iff_mem_zpowers.mpr (h.mem_zpowers hn g)

theorem symHom_surjective {B : Type*} [Group B] (hχ : Injective χ)
    (i : B →* A) (hi : ∀ g b, ρ g (i b) = i b)
    (hr : ∀ a, (∀ g, ρ g a = a) → a ∈ i.range) :
    Surjective (symHom ρ χ i hi) := by
  let := Fintype.ofFinite G
  have h := IsInvariant.of_injective hχ
  intro x
  obtain ⟨a, ha, he⟩ := symbol_surjective ρ (h.generates Nat.card_pos.ne') χ
    (congrArg Multiplicative.toAdd h.invGen_spec) x
  obtain ⟨b, rfl⟩ := hr a ha
  exact ⟨b, he⟩

end OAI.NumberTheory.Langlands.CFT
