module

public import OAI.NumberTheory.Langlands.ArchGLDefs

/-!
# Basic API for the archimedean correspondence
-/

@[expose] public section

noncomputable section

namespace OAI.NumberTheory.Langlands

variable {n : ℕ} {K : Type} [NontriviallyNormedField K] [LocalFld K] [IsArch K]
  {A : Multiset ArchBlock} {π σ : HilbRep (MGL n K)}

namespace ArchGL

section

variable {G : Type} [Group G] [TopologicalSpace G] {p s t : HilbRep G}

private lemma iso_congr (e : p.IsIso s) (f : p.IsIso t) : s.IsIso t := by
  obtain ⟨e, he⟩ := e
  obtain ⟨f, hf⟩ := f
  refine ⟨e.symm.trans f, ?_⟩
  rintro g y
  obtain ⟨x, rfl⟩ := e.surjective y
  rw [← he]
  simpa using hf g x

private lemma iso_refl (p : HilbRep G) : p.IsIso p :=
  ⟨.refl .., fun _ _ => rfl⟩

end

lemma Of.congr (h : Of π A) (e : π.IsIso σ) : Of σ A := by
  obtain ⟨hv, ι, _, _, b, h, rfl, f⟩ := h
  exact ⟨hv, ι, inferInstance, inferInstance, b, h, rfl, iso_congr e f⟩

lemma of_induce {ι : Type} [Fintype ι] [LinearOrder ι]
    (b : ι → ArchBlock) (h : ∑ i, (b i).dim = n)
    (hd : ∀ i, (b i).degree = absDegree K) (hu : ∀ i, (b i).Unitary) :
    Of (induce K b h) (Finset.univ.val.map b) := by
  refine ⟨⟨?_, ?_, ?_⟩, ι, inferInstance, inferInstance, b, h, rfl, iso_refl _⟩
  · simpa
  · simpa
  · rw [Multiset.map_map]
    exact h

lemma of_model (hv : Valid K n A) : Of (model K n A) A := by
  apply Classical.epsilon_spec (p := (Of · A))
  induction A using Quotient.ind with | _ l =>
  have e : Finset.univ.val.map l.get = (l : Multiset ArchBlock) := by
    rw [Fin.univ_val_map, List.ofFn_get]
  change Valid K n ↑l at hv
  rw [← e] at hv
  have h : ∑ i, (l.get i).dim = n := by
    have := hv.dim
    rw [Multiset.map_map] at this
    exact this
  change ∃ π, Of π ↑l
  rw [← e]
  exact ⟨_, hv, Fin l.length, inferInstance, inferInstance, l.get, h, rfl,
    iso_refl (induce K l.get h)⟩

lemma Of.archTempered (h : Of π A) : π.ArchTempered := ⟨_, h⟩

end ArchGL

lemma HilbDual.ArchTempered.of {p : HilbDual (MGL n K)} (h : p.ArchTempered) :
    ArchGL.Of p.rep p.archBlocks :=
  Classical.epsilon_spec h

end OAI.NumberTheory.Langlands
