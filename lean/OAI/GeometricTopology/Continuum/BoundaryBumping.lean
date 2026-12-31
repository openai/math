module

public import OAI.GeometricTopology.Continuum.Dust
public import OAI.GeometricTopology.Continuum.ConnectedComponentIn

/-!
# Boundary bumping

If a connected set meets both `t` and its complement, and its intersection
with `t` is compact, every component of that intersection meets the frontier
of `t`. The argument uses `component_pocket` to find a relatively clopen
neighborhood of a component that avoids the frontier.

In particular, every neighborhood within a nontrivial continuum contains a
nontrivial continuum. This makes `Dust` local and lets us glue across a closed set.
-/

public section

namespace OAI.GeometricTopology.Continuum

open Set _root_.Topology

variable {X : Type*} [TopologicalSpace X] {s t : Set X}

lemma not_dust : ¬ Dust s ↔
    ∃ t ⊆ s, IsCompact t ∧ IsPreconnected t ∧ t.Nontrivial := by
  simp only [Dust, not_forall, Set.not_subsingleton_iff, exists_prop]

lemma Dust.preimage {Y : Type*} [TopologicalSpace Y] {f : Y → X}
    (hs : Dust s) (hf : Continuous f) (hi : Function.Injective f) : Dust (f ⁻¹' s) := by
  intro t ht hc hcon x hx y hy
  exact hi (hs (image_subset_iff.mpr ht) (hc.image hf) (hcon.image f hf.continuousOn)
    (mem_image_of_mem _ hx) (mem_image_of_mem _ hy))

variable [T2Space X]

lemma component_meets_frontier_of_isCompact_inter
    (hs : IsPreconnected s) (hc : IsCompact (s ∩ t)) (hne : ¬ s ⊆ t)
    {x : X} (hx : x ∈ s ∩ t) :
    (connectedComponentIn (s ∩ t) x ∩ frontier t).Nonempty := by
  by_contra h
  have hu : connectedComponentIn (s ∩ t) x ⊆ interior t := by
    intro y hy
    by_contra hn
    exact h ⟨y, hy, subset_closure (connectedComponentIn_subset _ x hy).2, hn⟩
  obtain ⟨V, hV, hxV, hv, hcv⟩ := component_pocket hc hx isOpen_interior hu
  have hvt := hv.trans interior_subset
  rw [inter_assoc, inter_eq_self_of_subset_right hvt] at hcv
  obtain ⟨y, hy, hyt⟩ := not_subset.mp hne
  obtain ⟨z, hz, hzV, hz'⟩ := hs _ _ hV hcv.isClosed.isOpen_compl
    (fun z _ => (em (z ∈ V)).imp_right fun hn he => hn he.2)
    ⟨x, hx.1, hxV⟩ ⟨y, hy, fun he => hyt (hvt he.2)⟩
  exact hz' ⟨hz, hzV⟩

/-- A compact cut of a connected set contains a continuum from each point to the frontier. -/
lemma bump (hs : IsPreconnected s) (hc : IsCompact (s ∩ t)) (hne : ¬ s ⊆ t)
    {x : X} (hx : x ∈ s ∩ t) :
    ∃ K ⊆ s ∩ t, IsCompact K ∧ IsPreconnected K ∧ x ∈ K ∧ (K ∩ frontier t).Nonempty :=
  ⟨_, connectedComponentIn_subset _ x, component_compact hc, isPreconnected_connectedComponentIn,
    mem_connectedComponentIn hx, component_meets_frontier_of_isCompact_inter hs hc hne hx⟩

private lemma not_dust_cut (hs : IsPreconnected s) (hn : s.Nontrivial)
    (hc : IsCompact (s ∩ t)) {x : X} (hx : x ∈ s) (ht : x ∈ interior t) :
    ¬ Dust (s ∩ t) := by
  intro hd
  by_cases h : s ⊆ t
  · rw [inter_eq_self_of_subset_left h] at hc hd
    exact hn.not_subsingleton (hd subset_rfl hc hs)
  · obtain ⟨_, hk, hc, he, hxk, y, hyk, hy⟩ := bump hs hc h ⟨hx, interior_subset ht⟩
    obtain rfl := hd hk hc he hxk hyk
    exact hy.2 ht

/-- A nontrivial continuum remains non-dust in each point's neighborhood. -/
lemma not_dust_nhds (hs : IsPreconnected s) (hc : IsCompact s) (hn : s.Nontrivial)
    {x : X} (hx : x ∈ s) (ht : t ∈ 𝓝 x) : ¬ Dust (s ∩ t) := by
  obtain ⟨u, v, hu, hv, hsu, hxv, huv⟩ :=
    (hc.diff isOpen_interior).separation_of_notMem (x := x)
      (fun h => h.2 (mem_interior_iff_mem_nhds.mpr ht))
  have hx' : x ∈ interior uᶜ := interior_maximal huv.subset_compl_left hv hxv
  have hsub : s ∩ uᶜ ⊆ s ∩ t := fun _ h =>
    ⟨h.1, interior_subset (by_contra fun hn' => h.2 (hsu ⟨h.1, hn'⟩))⟩
  exact fun hd => not_dust_cut hs hn (hc.inter_right hu.isClosed_compl) hx hx' (hd.mono hsub)

lemma dust_of_local (h : ∀ x ∈ s, ∃ t ∈ 𝓝 x, Dust (s ∩ t)) : Dust s := by
  by_contra hd
  obtain ⟨_, hsub, hc, he, hn⟩ := not_dust.mp hd
  obtain ⟨x, hx⟩ := hn.nonempty
  obtain ⟨_, ht, hd⟩ := h x (hsub hx)
  exact not_dust_nhds he hc hn hx ht (hd.mono (inter_subset_inter_left _ hsub))

/-- A nontrivial continuum lies in any closed set that contains all of it except for dust. -/
lemma subset_of_dust_sdiff (hs : IsPreconnected s) (hc : IsCompact s) (hn : s.Nontrivial)
    (ht : IsClosed t) (h : Dust (s \ t)) : s ⊆ t := by
  intro x hx
  by_contra hn'
  exact not_dust_nhds hs hc hn hx (ht.isOpen_compl.mem_nhds hn') h

lemma dust_glue {u : Set X} (hc : IsClosed u) (h : Dust (s ∩ u)) (h' : Dust (s \ u)) :
    Dust s := by
  by_contra hd
  obtain ⟨K, hsub, hk, he, hn⟩ := not_dust.mp hd
  have hku := subset_of_dust_sdiff he hk hn hc
    (h'.mono fun _ hy => ⟨hsub hy.1, hy.2⟩)
  exact hn.not_subsingleton (h (subset_inter hsub hku) hk he)

lemma Dust.union (hs : Dust s) (ht : Dust t) (hc : IsClosed s) : Dust (s ∪ t) := by
  exact dust_glue hc (hs.mono inter_subset_right)
    (ht.mono fun _ h => h.1.resolve_left h.2)

lemma dust_inter_iUnion {ι : Type*} [Finite ι] {u : ι → Set X}
    (h : ∀ i, Dust (s ∩ u i)) (hc : ∀ i, IsClosed (u i)) : Dust (s ∩ ⋃ i, u i) := by
  suffices ∀ I : Set ι, I.Finite → Dust (s ∩ ⋃ i ∈ I, u i) by
    simpa only [biUnion_univ] using this _ (finite_univ : (univ : Set ι).Finite)
  intro I hI
  induction I, hI using Set.Finite.induction_on with
  | empty => simpa only [biUnion_empty, inter_empty] using (dust_empty (X := X))
  | @insert i _ _ _ ih =>
    rw [biUnion_insert]
    exact dust_glue (hc i) ((h i).mono fun _ hx => ⟨hx.1.1, hx.2⟩)
      (ih.mono fun _ hx => ⟨hx.1.1, hx.1.2.resolve_left hx.2⟩)

lemma Dust.isTotallyDisconnected (hs : Dust s) (hc : IsCompact s) :
    IsTotallyDisconnected s := by
  intro K hk he
  have h := closure_minimal hk hc.isClosed
  exact (hs h (hc.of_isClosed_subset isClosed_closure h) he.closure).anti subset_closure

/-- A compact dust has neighborhoods with frontier missing the dust. -/
lemma Dust.exists_open_frontier [NormalSpace X] {K U : Set X}
    (hs : Dust s) (hc : IsCompact s) (hK : IsClosed K) (hU : IsOpen U) (hKU : K ⊆ U) :
    ∃ V : Set X, IsOpen V ∧ K ⊆ V ∧ closure V ⊆ U ∧ Disjoint (frontier V) s := by
  have := isCompact_iff_compactSpace.mp hc
  have := totallyDisconnectedSpace_subtype_iff.mpr (hs.isTotallyDisconnected hc)
  let i : s → X := Subtype.val
  have hi : Continuous i := continuous_subtype_val
  obtain ⟨C, hC, hKC, hCU⟩ := exists_clopen_of_closed_subset_open
    (hK.preimage hi) (hU.preimage hi) (preimage_mono hKU)
  have hsub : K ∪ i '' C ⊆ U \ (i '' Cᶜ) := by
    rintro x (hx|⟨y, hy, rfl⟩)
    · refine ⟨hKU hx, ?_⟩
      rintro ⟨y, hy, rfl⟩
      exact hy (hKC hx)
    · refine ⟨hCU hy, ?_⟩
      rintro ⟨z, hz, hzy⟩
      obtain rfl := Subtype.ext hzy
      exact hz hy
  obtain ⟨V, hV, hKV, hVU⟩ := normal_exists_closure_subset
    (hK.union (hi.isClosedMap _ hC.isClosed))
    (hU.sdiff (hi.isClosedMap _ hC.compl.isClosed)) hsub
  refine ⟨V, hV, subset_union_left.trans hKV, hVU.trans sdiff_subset, disjoint_left.mpr ?_⟩
  intro x hx hx'
  by_cases hm : (⟨x, hx'⟩ : s) ∈ C
  · exact hx.2 (hV.interior_eq.symm ▸ hKV (Or.inr ⟨_, hm, rfl⟩))
  · exact (hVU hx.1).2 ⟨_, hm, rfl⟩

lemma Dust.isTotallyDisconnected_closed [LocallyCompactSpace X]
    (hs : Dust s) (hc : IsClosed s) : IsTotallyDisconnected s := by
  intro K hk he
  by_contra hn
  replace hn := not_subsingleton_iff.mp hn
  obtain ⟨x, hx⟩ := hn.nonempty
  obtain ⟨u, hu, hxu, -⟩ := exists_compact_subset isOpen_univ (mem_univ x)
  exact not_dust_cut he.closure (hn.mono subset_closure)
    (hu.inter_left isClosed_closure) (subset_closure hx) hxu
    (hs.mono (inter_subset_left.trans (closure_minimal hk hc)))

end OAI.GeometricTopology.Continuum
