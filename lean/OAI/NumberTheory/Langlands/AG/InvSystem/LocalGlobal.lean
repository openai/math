module

public import OAI.NumberTheory.Langlands.AG.InvSystem.Open

/-! # A local-global principle for inverse limits -/

@[expose] public section

namespace OAI.NumberTheory.Langlands.AG.InvSystem

open CategoryTheory

variable {k : Type} [CommRing k] {ι : Type} [Preorder ι]

open Space

variable [IsDirectedOrder ι]
variable {s : InvSystem k ι} {L : Space k} {π : (i : ι) → L ⟶ s.obj i}

/-- Suppose a property `P` of open sets at finite stages is preserved under
pullback, and preserved under binary unions possibly after pullback.
If every point of the limit lies above some such open, then at some stage
the property holds on the whole space.

The predicate should include openness in it; and e.g. compactness, if
one is working with quasi-compact opens. -/
lemma local_global [CompactSpace L.Pt]
    (h : s.IsLimit π) (detect : s.DetectOpen π)
    (P : (i : ι) → Set (s.obj i).Pt → Prop)
    (op : ∀ {i U}, P i U → IsOpen U)
    (start : ∃ i U, P i U)
    (pull : ∀ {i j U} (a : i ≤ j), P i U → P j (ptMap (s.map a) ⁻¹' U))
    (union : ∀ {i U V}, P i U → P i V →
      ∃ (j : ι) (a : i ≤ j), P j (ptMap (s.map a) ⁻¹' (U ∪ V)))
    (cover : ∀ x : L.Pt, ∃ i U, P i U ∧ ptMap (π i) x ∈ U) :
    ∃ i, P i Set.univ := by
  let J := Σ i, {U // P i U}
  let W (j : J) := ptMap (π j.1) ⁻¹' j.2.val
  have : Nonempty J := by obtain ⟨i, U, hU⟩ := start; exact ⟨⟨i, U, hU⟩⟩
  have hW (j : J) : IsOpen (W j) := (op j.2.property).preimage (continuous_ptMap _)
  have hcover : Set.univ ⊆ ⋃ j, W j := by
    intro x _
    obtain ⟨i, U, hU, hx⟩ := cover x
    exact Set.mem_iUnion.mpr ⟨⟨i, U, hU⟩, hx⟩
  have hdir : Directed (· ⊆ ·) W := by
    rintro ⟨i, U, hU⟩ ⟨j, V, hV⟩
    obtain ⟨l, a, b⟩ := exists_ge_ge i j
    obtain ⟨m, d, hP⟩ := union (pull a hU) (pull b hV)
    refine ⟨⟨m, _, hP⟩, fun x hx => Or.inl ?_, fun x hx => Or.inr ?_⟩
    · simpa only [W, Set.mem_preimage, ← ptMap_comp, h.comm] using hx
    · simpa only [W, Set.mem_preimage, ← ptMap_comp, h.comm] using hx
  obtain ⟨⟨i, U, hU⟩, hw⟩ := isCompact_univ.elim_directed_cover W hW hcover hdir
  obtain ⟨j, a, hj⟩ := detect i U (op hU) (fun x => hw (Set.mem_univ x))
  exact ⟨j, (Set.eq_univ_of_forall (s := ptMap (s.map a) ⁻¹' U) hj) ▸ pull a hU⟩

end OAI.NumberTheory.Langlands.AG.InvSystem
