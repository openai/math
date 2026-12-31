module

public import Mathlib.Topology.Spectral.ConstructibleTopology
public import Mathlib.Topology.Spectral.Basic

/-!
# Patch closed subsets
-/

@[expose] public section

namespace OAI.NumberTheory.Langlands.AG

open Topology TopologicalSpace

variable {X Y : Type*} [TopologicalSpace X] [TopologicalSpace Y]

/-- Closed in the patch (constructible) topology. -/
def PatchClosed (s : Set X) : Prop := IsClosed[constructibleTopology X] s

namespace PatchClosed

variable {s t : Set X}

lemma empty : PatchClosed (∅ : Set X) := @isClosed_empty _ (constructibleTopology _)
lemma univ : PatchClosed (Set.univ : Set X) := @isClosed_univ _ (constructibleTopology _)
lemma inter (hs : PatchClosed s) (ht : PatchClosed t) : PatchClosed (s ∩ t) :=
  @IsClosed.inter _ _ _ (constructibleTopology _) hs ht

lemma union (hs : PatchClosed s) (ht : PatchClosed t) : PatchClosed (s ∪ t) :=
  @IsClosed.union _ _ _ (constructibleTopology _) hs ht

lemma continuous {f : X → Y} (hf : Continuous f)
    (hc : ∀ s : Set Y, IsOpen s → IsCompact s → IsCompact (f ⁻¹' s)) :
    Continuous[constructibleTopology X, constructibleTopology Y] f := by
  apply continuous_generateFrom_iff.mpr
  rintro s (⟨ho, hk⟩ | ⟨ho, hk⟩)
  · exact (hc s ho hk).isOpen_constructibleTopology_of_isOpen (ho.preimage hf)
  · exact (hc _ ho.isOpen_compl hk).isOpen_constructibleTopology_of_isClosed
      (ho.preimage hf)

lemma of_basic (ho : IsOpen s) (hk : IsCompact s) : PatchClosed s := by
  have h : IsCompact sᶜᶜ := by rwa [compl_compl]
  exact @IsClosed.mk _ (constructibleTopology _) _
    (h.isOpen_constructibleTopology_of_isClosed ho.isClosed_compl)

section

variable [PrespectralSpace X]

lemma of_closed (hs : IsClosed s) : PatchClosed s :=
  hs.mono ((generateFrom_anti Set.subset_union_left).trans_eq
    PrespectralSpace.isTopologicalBasis.eq_generateFrom.symm)

/-- Separating by a compact open. -/
lemma separate {x y : X} (h : ¬ y ⤳ x) :
    ∃ s, IsOpen s ∧ IsCompact s ∧ x ∈ s ∧ y ∉ s := by
  rw [specializes_iff_forall_open] at h
  push Not at h
  obtain ⟨U, hU, hx, hy⟩ := h
  obtain ⟨s, ⟨ho, hk⟩, hm, hs⟩ :=
    PrespectralSpace.isTopologicalBasis.isOpen_iff.mp hU x hx
  exact ⟨s, ho, hk, hm, fun h => hy (hs h)⟩

omit [PrespectralSpace X] in
lemma basic_opens (ho : IsOpen s) (hk : IsCompact s) :
    IsOpen[constructibleTopology X] s ∧ IsOpen[constructibleTopology X] sᶜ := by
  refine ⟨hk.isOpen_constructibleTopology_of_isOpen ho, ?_⟩
  have h : IsCompact sᶜᶜ := by rwa [compl_compl]
  exact h.isOpen_constructibleTopology_of_isClosed ho.isClosed_compl

lemma t2 [T0Space X] : @T2Space X (constructibleTopology X) := by
  refine @T2Space.mk X (constructibleTopology X) ?_
  intro x y h
  by_cases he : x ⤳ y
  · obtain ⟨s, ho, hk, hx, hy⟩ := separate (fun h' => h (he.antisymm h').eq)
    obtain ⟨ha, hb⟩ := basic_opens ho hk
    exact ⟨s, sᶜ, ha, hb, hx, hy, disjoint_compl_right⟩
  · obtain ⟨s, ho, hk, hy, hx⟩ := separate he
    obtain ⟨ha, hb⟩ := basic_opens ho hk
    exact ⟨sᶜ, s, hb, ha, hx, hy, disjoint_compl_left⟩

end

variable [SpectralSpace X]

lemma compact_space : @CompactSpace X (constructibleTopology X) :=
  @Function.Surjective.compactSpace (WithConstructibleTopology X) X _
    (constructibleTopology X) _ (WithTopology.continuous_ofTopology _) _
    (WithTopology.ofTopology_surjective _)

lemma compact (hs : PatchClosed s) : @IsCompact X (constructibleTopology X) s := by
  have hc := compact_space (X := X)
  let := constructibleTopology X
  exact IsClosed.isCompact hs

lemma image [SpectralSpace Y] (hs : PatchClosed s) {f : X → Y} (hf : Continuous f)
    (hc : ∀ t : Set Y, IsOpen t → IsCompact t → IsCompact (f ⁻¹' t)) :
    PatchClosed (f '' s) := by
  have h := continuous hf hc
  have hs := hs.compact
  have := t2 (X := Y)
  let := constructibleTopology X
  let := constructibleTopology Y
  exact (hs.image h).isClosed

lemma nonempty_sInter {A : Set (Set X)} (hc : ∀ t ∈ A, PatchClosed t)
    (h : ∀ t ⊆ A, t.Finite → (⋂₀ t).Nonempty) : (⋂₀ A).Nonempty :=
  @CompactSpace.nonempty_sInter X (constructibleTopology X) compact_space _ hc h

lemma exists_specializes (hs : PatchClosed s) {y : X} (hy : y ∈ closure s) :
    ∃ x ∈ s, x ⤳ y := by
  by_contra! h
  choose U ho hk hym hxm using fun x : s => separate (h x x.property)
  obtain ⟨F, hF⟩ := @IsCompact.elim_finite_subcover X (constructibleTopology X) s _
    hs.compact (fun x => (U x)ᶜ) (fun x => (basic_opens (ho x) (hk x)).2)
    (fun x hx => Set.mem_iUnion.mpr ⟨⟨x, hx⟩, hxm ⟨x, hx⟩⟩)
  have hc : IsClosed (⋃ x ∈ F, (U x)ᶜ) :=
    F.finite_toSet.isClosed_biUnion (fun x _ => (ho x).isClosed_compl)
  obtain ⟨x, _, hn⟩ := Set.mem_iUnion₂.mp (closure_minimal hF hc hy)
  exact hn (hym x)

lemma closed_of_stable (hs : PatchClosed s) (h : StableUnderSpecialization s) : IsClosed s :=
  isClosed_of_closure_subset (fun _ hy => by
    obtain ⟨_, hx, he⟩ := hs.exists_specializes hy; exact h he hx)

end PatchClosed

/-- Spectral spaces of dimension at most one admit binary cover
shrinkings with split-able overlap. Given compact open sets Cᵢ
(think a cover of the overlap), on the new overlap they will be
relatively clopen. -/
lemma shrink_dim_one [SpectralSpace X]
    (hd : ∀ x y z : X, x ⤳ y → y ⤳ z → x = y ∨ y = z)
    {U V : Set X} (hu : IsOpen U) (hku : IsCompact U) (hv : IsOpen V)
    {ι : Type*} [Finite ι] (C : ι → Set X)
    (ho : ∀ i, IsOpen (C i)) (hk : ∀ i, IsCompact (C i)) :
    ∃ W ⊆ V, IsOpen W ∧ U ∪ W = U ∪ V ∧ ∀ i, IsOpen ((U ∩ W) \ C i) := by
  let Z i := (closure (C i) \ C i) ∩ U
  have hz (i) : IsClosed (Z i) := by
    refine (PatchClosed.inter (PatchClosed.of_closed (isClosed_closure.sdiff (ho i)))
      (PatchClosed.of_basic hu hku)).closed_of_stable ?_
    intro y z he hy
    obtain ⟨x, hx, hxy⟩ :=
      (PatchClosed.of_basic (ho i) (hk i)).exists_specializes hy.1.1
    rcases hd _ _ _ hxy he with rfl|rfl
    · exact (hy.1.2 hx).elim
    · exact hy
  let W := V \ ⋃ i, Z i
  have hw : IsOpen W := hv.sdiff (isClosed_iUnion_of_finite hz)
  refine ⟨W, Set.sdiff_subset, hw, Set.Subset.antisymm
    (Set.union_subset_union_right _ Set.sdiff_subset) ?_, fun i => ?_⟩
  · intro x hx
    by_cases h : x ∈ U
    · exact .inl h
    · exact .inr ⟨hx.resolve_left h,
        fun hz => h ((Set.mem_iUnion.mp hz).choose_spec.2)⟩
  · have e : (U ∩ W) \ C i = (U ∩ W) \ closure (C i) := by
      refine Set.Subset.antisymm ?_ (Set.sdiff_subset_sdiff_right subset_closure)
      intro x hx
      exact ⟨hx.1, fun h =>
        hx.1.2.2 (Set.mem_iUnion.mpr ⟨i, ⟨h, hx.2⟩, hx.1.1⟩)⟩
    rw [e]
    exact (hu.inter hw).sdiff isClosed_closure

end OAI.NumberTheory.Langlands.AG
