module

public import OAI.MathematicalPhysics.VacuumCollapse.StableAttractors.GeoGlueSeamModels

/-!
# Relative closed sets and embeddings

Tools for closed subsets and embeddings on subsets (statements in
ambient spaces with relative filters, rather than maps of subtypes).
The corresponding API for relative open sets is in Atlas (Chart).
-/

public section

noncomputable section

namespace OAI.MathematicalPhysics.VacuumCollapse.StableAttractors

open Set Filter
open scoped Topology

set_option autoImplicit false

variable {P Q R : Type} [TopologicalSpace P] [TopologicalSpace Q] [TopologicalSpace R]

/-! ## Relative closed sets -/

section Closed

variable {s t u : Set P} {p : P}

theorem relClosed_self : RelClosed s s := ⟨Subset.rfl, inter_subset_right⟩

theorem relClosed_of_closed (ht : IsClosed t) (h : t ⊆ s) : RelClosed s t :=
  ⟨h, by rw [ht.closure_eq]; exact inter_subset_left⟩

theorem relClosed_empty : RelClosed s ∅ :=
  relClosed_of_closed isClosed_empty (empty_subset _)

theorem relClosed_inter (ht : IsClosed t) : RelClosed s (s ∩ t) :=
  ⟨inter_subset_left, fun _ h => ⟨h.2, closure_minimal inter_subset_right ht h.1⟩⟩

theorem relClosed_iff : RelClosed s t ↔ ∃ u, IsClosed u ∧ t = s ∩ u := by
  constructor
  · intro h
    exact ⟨_, isClosed_closure, Subset.antisymm (subset_inter h.1 subset_closure)
      (by rw [inter_comm]; exact h.2)⟩
  · rintro ⟨u, hu, rfl⟩
    exact relClosed_inter hu

namespace RelClosed

variable (h : RelClosed s t)
include h

theorem subset : t ⊆ s := h.1

theorem mem (hp : p ∈ t) : p ∈ s := h.1 hp

theorem of_closure (hp : p ∈ s) (hpt : p ∈ closure t) : p ∈ t := h.2 ⟨hpt, hp⟩

theorem isClosed (hs : IsClosed s) : IsClosed t := by
  obtain ⟨u, hu, rfl⟩ := relClosed_iff.mp h
  exact hs.inter hu

theorem isCompact (hs : IsCompact s) : IsCompact t := by
  obtain ⟨u, hu, rfl⟩ := relClosed_iff.mp h
  exact hs.inter_right hu

theorem trans (h' : RelClosed t u) : RelClosed s u :=
  ⟨h'.1.trans h.1, fun _ hp => h'.of_closure
    (h.of_closure hp.2 (closure_mono h'.1 hp.1)) hp.1⟩

theorem restrict (hu : u ⊆ s) : RelClosed u (u ∩ t) :=
  ⟨inter_subset_left, fun _ hp =>
    ⟨hp.2, h.of_closure (hu hp.2) (closure_mono inter_subset_right hp.1)⟩⟩

theorem inter (h' : RelClosed s u) : RelClosed s (t ∩ u) :=
  h.trans (h'.restrict h.1)

theorem mono (hu : u ⊆ s) (htu : t ⊆ u) : RelClosed u t :=
  ⟨htu, fun _ hp => h.of_closure (hu hp.2) hp.1⟩

theorem union (h' : RelClosed s u) : RelClosed s (t ∪ u) :=
  ⟨union_subset h.1 h'.1, by
    rw [closure_union, union_inter_distrib_right]
    exact union_subset_union h.2 h'.2⟩

theorem preimage {v : Set Q} {f : Q → P} (hm : MapsTo f v s) (hf : ContinuousOn f v) :
    RelClosed v (v ∩ f ⁻¹' t) :=
  ⟨inter_subset_left, fun _ hp =>
    ⟨hp.2, h.of_closure (hm hp.2)
      (((hf _ hp.2).mono inter_subset_left).mem_closure hp.1 inter_subset_right)⟩⟩

theorem relOpen_diff : RelOpen s (s \ t) := by
  refine ⟨sdiff_subset, fun x hx => ?_⟩
  have hf : ¬ ∃ᶠ y in 𝓝 x, y ∈ t := fun hn => hx.2 (h.of_closure hx.1 hn.mem_closure)
  exact inter_mem self_mem_nhdsWithin (mem_nhdsWithin_of_mem_nhds (not_frequently.mp hf))

end RelClosed

theorem RelOpen.relClosed_diff (h : RelOpen s t) : RelClosed s (s \ t) := by
  refine ⟨sdiff_subset, fun x hx => ⟨hx.2, fun hxt => ?_⟩⟩
  obtain ⟨_, hy, hn⟩ := ((mem_closure_iff_frequently.mp hx.1).and_eventually
    (mem_nhdsWithin_iff_eventually.mp (h.2 x hxt))).exists
  exact hy.2 (hn hy.1)

theorem relClosed_iff_subtype :
    RelClosed s t ↔ t ⊆ s ∧ IsClosed (Subtype.val ⁻¹' t : Set s) := by
  rw [relClosed_iff, isClosed_induced_iff]
  constructor
  · rintro ⟨u, hu, rfl⟩
    exact ⟨inter_subset_left, u, hu, by rw [inter_comm, Subtype.preimage_coe_inter_self]⟩
  · rintro ⟨h, u, hu, e⟩
    refine ⟨u, hu, ?_⟩
    rw [← Subtype.image_preimage_coe, e, Subtype.image_preimage_coe,
      inter_eq_self_of_subset_right h]

end Closed

/-! ## Relative embeddings -/

variable {s s' : Set P} {t t' : Set Q} {u : Set R}
variable {f f' : P → Q} {g : Q → R} {x : P}

namespace RelEmbedding

variable (hf : RelEmbedding s t f)
include hf

theorem tendsto (hx : x ∈ s) : Tendsto f (𝓝[s] x) (𝓝[t] (f x)) :=
  (hf.cont _ hx).tendsto_nhdsWithin hf.maps

theorem tendsto_image (hx : x ∈ s) : Tendsto f (𝓝[s] x) (𝓝[f '' s] (f x)) :=
  (hf.cont _ hx).tendsto_nhdsWithin (mapsTo_image f s)

theorem inv_tendsto {A : Type*} {l : Filter A} {a : A → P}
    (hx : x ∈ s) (ha : ∀ᶠ i in l, a i ∈ s)
    (hl : Tendsto (f ∘ a) l (𝓝 (f x))) : Tendsto a l (𝓝[s] x) := by
  rw [Tendsto, ← map_map] at hl
  exact le_inf (hf.tendsto_inv x hx (map a l) ha hl) (le_principal_iff.mpr ha)

theorem restrict (hs : s' ⊆ s) (hm : MapsTo f s' t') : RelEmbedding s' t' f :=
  ⟨hm, hf.inj.mono hs, hf.cont.mono hs,
    fun _ hx l hl => hf.tendsto_inv _ (hs hx) l (mem_of_superset hl hs)⟩

theorem image : RelEmbedding s (f '' s) f :=
  hf.restrict Subset.rfl (mapsTo_image f s)

theorem congr (e : EqOn f' f s) : RelEmbedding s t f' := by
  refine ⟨hf.maps.congr e.symm, hf.inj.congr e.symm, hf.cont.congr e, ?_⟩
  intro x hx l hl h
  rw [e hx] at h
  exact hf.tendsto_inv x hx l hl (h.congr' (mem_of_superset hl e))

theorem map_nhdsWithin (hx : x ∈ s) :
    map f (𝓝[s] x) = 𝓝[f '' s] (f x) := by
  refine le_antisymm (hf.tendsto_image hx) ?_
  rw [nhdsWithin, ← map_principal, ← Filter.push_pull']
  exact map_mono (le_inf (hf.tendsto_inv x hx _ (le_principal_iff.mp inf_le_right)
    (map_le_iff_le_comap.mpr inf_le_left)) inf_le_right)

theorem homeoOn {i : Q → P} (hi : LeftInvOn i f s) :
    HomeoOn s (f '' s) f i := by
  refine ⟨mapsTo_image f s, ?_, hi, hi.rightInvOn_image, hf.cont, ?_⟩
  · rintro _ ⟨x, hx, rfl⟩
    rwa [hi hx]
  · rintro _ ⟨x, hx, rfl⟩
    have he : i ∘ f =ᶠ[𝓝[s] x] id := mem_of_superset self_mem_nhdsWithin hi
    rw [ContinuousWithinAt, ← hf.map_nhdsWithin hx, hi hx, Tendsto,
      map_map, Filter.map_congr he, map_id]
    exact nhdsWithin_le_nhds

theorem onto_of_mem (hx : x ∈ s) (hm : f '' s ∈ 𝓝[t] (f x)) :
    𝓝[t] (f x) ≤ map f (𝓝[s] x) := by
  rw [hf.map_nhdsWithin hx]
  exact le_inf nhdsWithin_le_nhds (le_principal_iff.mpr hm)

theorem image_relOpen (hs : RelOpen s s') : RelOpen (f '' s) (f '' s') := by
  refine ⟨image_mono hs.1, ?_⟩
  rintro _ ⟨x, hx, rfl⟩
  rw [← hf.map_nhdsWithin (hs.1 hx)]
  exact image_mem_map (hs.2 x hx)

theorem image_relClosed (hs : RelClosed s s') : RelClosed (f '' s) (f '' s') := by
  have h := (hf.image_relOpen hs.relOpen_diff).relClosed_diff
  rwa [hf.inj.image_sdiff, inter_eq_self_of_subset_right hs.1,
    sdiff_sdiff_eq_self (image_mono hs.1)] at h

end RelEmbedding

theorem RelEmbedding.comp (hg : RelEmbedding t u g) (hf : RelEmbedding s t f) :
    RelEmbedding s u (g ∘ f) :=
  ⟨hg.maps.comp hf.maps, hg.inj.comp hf.inj hf.maps, hg.cont.comp hf.cont hf.maps,
    fun _ hx l hl h => hf.tendsto_inv _ hx l hl
      ((hg.inv_tendsto (hf.maps hx) (mem_of_superset hl hf.maps) h).mono_right
        nhdsWithin_le_nhds)⟩

theorem RelEmbedding.of_comp (hg : ContinuousOn g t)
    (hm : MapsTo f s t) (hf : ContinuousOn f s)
    (h : RelEmbedding s u (g ∘ f)) :
    RelEmbedding s t f :=
  ⟨hm, fun _ hx _ hy e => h.inj hx hy (congrArg g e), hf,
    fun x hx l hl p => h.tendsto_inv x hx l hl
      ((hg _ (hm hx)).tendsto.comp
        (tendsto_nhdsWithin_iff.mpr ⟨p, mem_of_superset hl hm⟩))⟩

theorem RelEmbedding.id (s : Set P) : RelEmbedding s s id :=
  ⟨mapsTo_id s, injOn_id s, continuousOn_id, fun _ _ _ _ h => tendsto_id'.mp h⟩

theorem RelEmbedding.of_leftInv {i : Q → P} (hm : MapsTo f s t)
    (hf : ContinuousOn f s) (hi : ContinuousOn i (f '' s)) (hl : LeftInvOn i f s) :
    RelEmbedding s t f :=
  (RelEmbedding.of_comp hi (mapsTo_image f s) hf
    ((RelEmbedding.id s).congr hl)).restrict Subset.rfl hm

theorem HomeoOn.relEmbedding {i : Q → P} (h : HomeoOn s t f i) : RelEmbedding s t f :=
  RelEmbedding.of_leftInv h.maps h.cont (h.inv_cont.mono h.maps.image_subset) h.left

theorem RelEmbedding.of_onto (hm : MapsTo f s t) (hf : ContinuousOn f s) (hi : InjOn f s)
    (ho : ∀ x ∈ s, 𝓝[t] (f x) ≤ map f (𝓝[s] x)) :
    RelEmbedding s t f := by
  refine ⟨hm, hi, hf, ?_⟩
  intro x hx l hl p v hv
  have h : Tendsto f l (𝓝[t] (f x)) :=
    tendsto_nhdsWithin_iff.mpr ⟨p, mem_of_superset hl hm⟩
  have hmem : f ⁻¹' (f '' (v ∩ s)) ∈ l :=
    h (ho x hx (image_mem_map (inter_mem (mem_nhdsWithin_of_mem_nhds hv) self_mem_nhdsWithin)))
  refine mem_of_superset (inter_mem hl hmem) ?_
  rintro y ⟨hy, z, ⟨hz, hz'⟩, he⟩
  exact hi hz' hy he ▸ hz

theorem relOpen_image (hm : MapsTo f s t)
    (ho : ∀ x ∈ s, 𝓝[t] (f x) ≤ map f (𝓝[s] x)) :
    RelOpen t (f '' s) := by
  refine ⟨hm.image_subset, ?_⟩
  rintro _ ⟨x, hx, rfl⟩
  exact ho x hx (image_mem_map self_mem_nhdsWithin)

/-- A relation sending closed sets to closed sets has upper semicontinuous
fibers: local conditions on the fiber also hold on neighboring fibers. -/
theorem eventually_of_closed_image (D : P → Q → Prop)
    (hc : ∀ v, RelClosed s v → RelClosed t {y | ∃ x ∈ v, D x y})
    {y : Q} (hy : y ∈ t) {F : P → Prop}
    (h : ∀ x ∈ s, D x y → ∀ᶠ x' in 𝓝[s] x, F x') :
    ∀ᶠ y' in 𝓝[t] y, ∀ x ∈ s, D x y' → F x := by
  let v := s ∩ {x | ∀ᶠ x' in 𝓝[s] x, F x'}
  have op : RelOpen s v :=
    ⟨inter_subset_left, fun _ hx => inter_mem self_mem_nhdsWithin
      (eventually_eventually_nhdsWithin.mpr hx.2)⟩
  have hn : ¬ ∃ x ∈ s \ v, D x y := by
    rintro ⟨x, hx, hd⟩
    exact hx.2 ⟨hx.1, h x hx.1 hd⟩
  filter_upwards [(hc _ op.relClosed_diff).relOpen_diff.2 y ⟨hy, hn⟩] with _ hz x hx hd
  by_contra hf
  exact hz.2 ⟨x, ⟨hx, fun hv => hf (mem_of_mem_nhdsWithin hx hv.2)⟩, hd⟩

namespace RelClosedEmbedding

theorem closed_image (hf : RelClosedEmbedding s t f) (hs : RelClosed s s') :
    RelClosed t (f '' s') :=
  hf.closed.trans (hf.image_relClosed hs)

/-- Push a local property through a closed embedding. -/
theorem push_eventually (hf : RelClosedEmbedding s t f)
    {y : Q} (hy : y ∈ t) {F : P → Prop}
    (h : ∀ x ∈ s, f x = y → ∀ᶠ x' in 𝓝[s] x, F x') :
    ∀ᶠ y' in 𝓝[t] y, ∀ x ∈ s, f x = y' → F x :=
  eventually_of_closed_image _ (fun _ => hf.closed_image) hy h

theorem restrict (hf : RelClosedEmbedding s t f) (hs : RelClosed s s') :
    RelClosedEmbedding s' t f :=
  ⟨hf.toRelEmbedding.restrict hs.1 (hf.maps.mono_left hs.1), hf.closed_image hs⟩

theorem comp (hg : RelClosedEmbedding t u g) (hf : RelClosedEmbedding s t f) :
    RelClosedEmbedding s u (g ∘ f) :=
  ⟨hg.toRelEmbedding.comp hf.toRelEmbedding,
    by rw [image_comp]; exact hg.closed_image hf.closed⟩

theorem congr (hf : RelClosedEmbedding s t f) (e : EqOn f' f s) :
    RelClosedEmbedding s t f' :=
  ⟨hf.toRelEmbedding.congr e, by rw [e.image_eq]; exact hf.closed⟩

theorem of_closed (hm : MapsTo f s t) (hf : ContinuousOn f s) (hi : InjOn f s)
    (hc : ∀ v, RelClosed s v → RelClosed t (f '' v)) :
    RelClosedEmbedding s t f := by
  refine ⟨⟨hm, hi, hf, ?_⟩, hc _ relClosed_self⟩
  intro x hx l hl p v hv
  have ev := eventually_of_closed_image (fun x y => f x = y) hc (hm hx)
    (F := fun z => z ∈ v) (fun _ hy e => mem_nhdsWithin_of_mem_nhds ((hi hy hx e).symm ▸ hv))
  have h : Tendsto f l (𝓝[t] (f x)) :=
    tendsto_nhdsWithin_iff.mpr ⟨p, mem_of_superset hl hm⟩
  exact mem_of_superset (inter_mem hl (h ev)) fun y hy => hy.2 y hy.1 rfl

theorem of_compact [T2Space Q] (hs : IsCompact s)
    (hm : MapsTo f s t) (hf : ContinuousOn f s) (hi : InjOn f s) :
    RelClosedEmbedding s t f :=
  of_closed hm hf hi fun _ hv => relClosed_of_closed
    ((hv.isCompact hs).image_of_continuousOn (hf.mono hv.1)).isClosed
    (hm.mono_left hv.1).image_subset

end RelClosedEmbedding

variable {d e : ℕ} {M : Atlas d} {N : Atlas e} {k : ℕ∞}

theorem Atlas.Embedding.relEmbedding {F : M → N} (hf : M.Embedding N k F) :
    RelEmbedding M.pts N.pts F :=
  ⟨hf.maps, hf.inj, hf.cont, hf.tendsto_inv⟩

theorem Atlas.Map.embedding_of_relEmbedding {F : M → N} (hf : M.Map N k F)
    (he : RelEmbedding M.pts N.pts F)
    (hi : ∀ p ∈ M.pts, Function.Injective (M.diff N F p).mv) :
    M.Embedding N k F :=
  ⟨hf, he.inj, he.tendsto_inv, hi⟩

end OAI.MathematicalPhysics.VacuumCollapse.StableAttractors
