module

public import OAI.NumberTheory.Langlands.AG.SchemeDefs

/-!
# Finite chart cover
-/

@[expose] public section

open CategoryTheory CategoryTheory.Limits

noncomputable section
namespace OAI.NumberTheory.Langlands.AG

lemma exists_fin_subcover {T : Type*} [TopologicalSpace T] {s : Set T} (hs : IsCompact s)
    {ι : Type*} (U : ι → Set T) (hU : ∀ i, IsOpen (U i)) (h : ∀ x ∈ s, ∃ i, x ∈ U i) :
    ∃ (n : ℕ) (a : Fin n → ι), ∀ x ∈ s, ∃ j, x ∈ U (a j) := by
  obtain ⟨v, hv⟩ := hs.elim_finite_subcover U hU (fun x hx => Set.mem_iUnion.mpr (h x hx))
  let e := Fintype.equivFin v
  refine ⟨_, fun j => e.symm j, fun x hx => ?_⟩
  obtain ⟨i, hi, hm⟩ := Set.mem_iUnion₂.mp (hv hx)
  exact ⟨e ⟨i, hi⟩, by simpa using hm⟩

variable {k : Type} [CommRing k]

lemma Chart.fin_cover (X : Space k) [IsScheme X] [CompactSpace X.Pt] :
    ∃ (n : ℕ) (c : Fin n → Chart X), ∀ p, ∃ i, p ∈ (c i).range := by
  obtain ⟨n, c, h⟩ := exists_fin_subcover (isCompact_univ (X := X.Pt))
    range isOpen_range (fun p _ => cover p)
  exact ⟨n, c, fun p => h p trivial⟩

end OAI.NumberTheory.Langlands.AG
