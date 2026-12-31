module

public import OAI.MathematicalPhysics.VacuumCollapse.StableAttractors.GeoAtlasNear
public import OAI.MathematicalPhysics.VacuumCollapse.StableAttractors.GeoAtlasConstruct
public import OAI.MathematicalPhysics.VacuumCollapse.StableAttractors.Atlas.GeoAtlasLocal
import OAI.MathematicalPhysics.VacuumCollapse.StableAttractors.GeoTensorBaseFacts

-- internal

/-!
# Charts and transitions

API for the relative topology (`RelOpen`, `HomeoOn`) and charts.
Validity, compatibility, interior, shrinking charts.

The compatibility condition starts out one-way; we prove symmetry as well as
transitivity, even at a point (`CompatAt`). Thus to validate a chart against an
atlas we can compare locally to a single compatible chart in one direction
(`Atlas.isChart_of_local`).
-/

@[expose] public section
noncomputable section

namespace OAI.MathematicalPhysics.VacuumCollapse.StableAttractors

open Set Filter
open scoped Topology Accelerate FastAdditive
set_option autoImplicit false

/-! ## Topology of subsets -/

section topology

variable {P Q R : Type*}
  [TopologicalSpace P] [TopologicalSpace Q] [TopologicalSpace R]

section

variable {s t u : Set P} {p : P}

theorem relOpen_self : RelOpen s s := /-impl-/
  ⟨.rfl, fun _ _ => self_mem_nhdsWithin⟩

theorem relOpen_empty : RelOpen s ∅ := /-impl-/
  ⟨empty_subset _, fun _ h => h.elim⟩

theorem relOpen_iff_subtype :
    RelOpen s t ↔ t ⊆ s ∧ IsOpen (Subtype.val ⁻¹' t : Set s) := /-impl-/ by
  unfold RelOpen
  refine and_congr_right fun h => ?_
  rw [isOpen_iff_mem_nhds]
  constructor
  · intro ho x hx
    change t ∈ map Subtype.val (𝓝 x)
    rw [map_nhds_subtype_val]
    exact ho x hx
  · intro ho x hx
    rw [← map_nhds_subtype_val (⟨x, h hx⟩ : s)]
    exact ho _ hx

theorem relOpen_iff : RelOpen s t ↔ ∃ u, IsOpen u ∧ t = s ∩ u := /-impl-/ by
  rw [relOpen_iff_subtype, isOpen_induced_iff]
  constructor
  · rintro ⟨hs, u, ho, hu⟩
    refine ⟨u, ho, ?_⟩
    ext x
    have he (hx : x ∈ s) : x ∈ u ↔ x ∈ t := Set.ext_iff.mp hu ⟨x, hx⟩
    exact ⟨fun h => ⟨hs h, (he (hs h)).mpr h⟩, fun h => (he h.1).mp h.2⟩
  · rintro ⟨u, ho, rfl⟩
    exact ⟨inter_subset_left, u, ho, by ext; simp⟩

theorem relOpen_inter (ht : IsOpen t) : RelOpen s (s ∩ t) := /-impl-/
  relOpen_iff.mpr ⟨t, ht, rfl⟩

theorem relOpen_of_open (ht : IsOpen t) (h : t ⊆ s) : RelOpen s t := /-impl-/
  relOpen_iff.mpr ⟨t, ht, (inter_eq_self_of_subset_right h).symm⟩

theorem relOpen_iUnion {ι : Sort*} {f : ι → Set P} (h : ∀ i, RelOpen s (f i)) :
    RelOpen s (⋃ i, f i) := /-impl-/ by
  refine ⟨iUnion_subset fun i => (h i).1, fun x hx => ?_⟩
  obtain ⟨i, hi⟩ := mem_iUnion.mp hx
  exact mem_of_superset ((h i).2 x hi) (subset_iUnion _ i)

theorem exists_relOpen (hp : p ∈ s) (ht : t ∈ 𝓝[s] p) :
    ∃ u, RelOpen s u ∧ p ∈ u ∧ u ⊆ t := /-impl-/ by
  obtain ⟨u, ho, hu, h⟩ := mem_nhdsWithin.mp ht
  exact ⟨s ∩ u, relOpen_inter ho, ⟨hp, hu⟩, inter_comm u s ▸ h⟩

namespace RelOpen

variable (h : RelOpen s t)
include h

theorem subset : t ⊆ s := /-impl-/
  h.1

theorem mem (hp : p ∈ t) : p ∈ s := /-impl-/
  h.subset hp

theorem nhds (hp : p ∈ t) : t ∈ 𝓝[s] p := /-impl-/
  h.2 _ hp

theorem nhdsWithin_eq (hp : p ∈ t) : 𝓝[t] p = 𝓝[s] p := /-impl-/
  le_antisymm (nhdsWithin_mono _ h.subset) (nhdsWithin_le_of_mem (h.nhds hp))

theorem isOpen (hs : IsOpen s) : IsOpen t := /-impl-/ by
  obtain ⟨v, ho, rfl⟩ := relOpen_iff.mp h
  exact hs.inter ho

theorem trans (h' : RelOpen t u) : RelOpen s u := /-impl-/
  ⟨h'.subset.trans h.subset, fun _ hp =>
    h.nhdsWithin_eq (h'.mem hp) ▸ h'.nhds hp⟩

theorem inter (h' : RelOpen s u) : RelOpen s (t ∩ u) := /-impl-/
  ⟨inter_subset_left.trans h.subset, fun _ hp =>
    inter_mem (h.nhds hp.1) (h'.nhds hp.2)⟩

theorem union (h' : RelOpen s u) : RelOpen s (t ∪ u) := /-impl-/
  ⟨union_subset h.subset h'.subset, fun _ hp =>
    hp.elim (fun hp => mem_of_superset (h.nhds hp) subset_union_left)
      (fun hp => mem_of_superset (h'.nhds hp) subset_union_right)⟩

theorem restrict (hu : u ⊆ s) : RelOpen u (u ∩ t) := /-impl-/
  ⟨inter_subset_left, fun _ hp =>
    inter_mem self_mem_nhdsWithin (nhdsWithin_mono _ hu (h.nhds hp.2))⟩

theorem mono (hu : u ⊆ s) (htu : t ⊆ u) : RelOpen u t := /-impl-/
  ⟨htu, fun _ hp => nhdsWithin_mono _ hu (h.nhds hp)⟩

theorem preimage {v : Set Q} {f : Q → P} (hm : MapsTo f v s) (hf : ContinuousOn f v) :
    RelOpen v (v ∩ f ⁻¹' t) := /-impl-/
  ⟨inter_subset_left, fun _ hp =>
    inter_mem self_mem_nhdsWithin
      ((hf _ hp.1).tendsto_nhdsWithin hm (h.nhds hp.2))⟩

theorem mem_interior_iff (hp : p ∈ t) : p ∈ interior t ↔ p ∈ interior s := /-impl-/ by
  rw [mem_interior_iff_mem_nhds, mem_interior_iff_mem_nhds,
    ← nhdsWithin_eq_nhds, ← nhdsWithin_eq_nhds, h.nhdsWithin_eq hp]

end RelOpen
end

theorem homeoOn_id (s : Set P) : HomeoOn s s id id := /-impl-/
  ⟨mapsTo_id _, mapsTo_id _, leftInvOn_id _, leftInvOn_id _, continuousOn_id, continuousOn_id⟩

namespace HomeoOn

theorem of_left {s : Set P} {f : P → Q} {g : Q → P}
    (hl : LeftInvOn g f s) (hf : ContinuousOn f s) (hg : ContinuousOn g (f '' s)) :
    HomeoOn s (f '' s) f g := /-impl-/
  ⟨mapsTo_image _ _, hl.mapsTo (surjOn_image ..), hl, hl.rightInvOn_image, hf, hg⟩

variable {s s' : Set P} {t t' : Set Q} {f : P → Q} {g : Q → P} {p : P}
  (h : HomeoOn s t f g)
include h

theorem symm : HomeoOn t s g f := /-impl-/
  ⟨h.inv_maps, h.maps, h.right, h.left, h.inv_cont, h.cont⟩

theorem then_comp {u : Set R} {f' : Q → R} {g' : R → Q} (h' : HomeoOn t u f' g') :
    HomeoOn s u (f' ∘ f) (g ∘ g') := /-impl-/
  ⟨h'.maps.comp h.maps, h.inv_maps.comp h'.inv_maps,
    h.left.comp h'.left h.maps, h'.right.comp h.right h'.inv_maps,
    h'.cont.comp h.cont h.maps, h.inv_cont.comp h'.inv_cont h'.inv_maps⟩

theorem inj : InjOn f s := /-impl-/
  h.left.injOn

theorem surj : SurjOn f s t := /-impl-/
  h.right.surjOn h.inv_maps

theorem bij : BijOn f s t := /-impl-/
  ⟨h.maps, h.inj, h.surj⟩

theorem image_eq : f '' s = t := /-impl-/
  h.bij.image_eq

theorem tendsto (hp : p ∈ s) : Tendsto f (𝓝[s] p) (𝓝[t] (f p)) := /-impl-/
  (h.cont _ hp).tendsto_nhdsWithin h.maps

theorem map_nhdsWithin (hp : p ∈ s) : Filter.map f (𝓝[s] p) = 𝓝[t] (f p) := /-impl-/ by
  refine le_antisymm (h.tendsto hp) ?_
  have hg := h.symm.tendsto (h.maps hp)
  rw [h.left hp] at hg
  exact le_map_of_right_inverse h.right.eqOn.eventuallyEq_nhdsWithin hg

theorem image_relOpen (hs : RelOpen s s') : RelOpen t (f '' s') := /-impl-/ by
  refine ⟨image_subset_iff.mpr (hs.subset.trans h.maps), ?_⟩
  rintro _ ⟨x, hx, rfl⟩
  rw [← h.map_nhdsWithin (hs.mem hx)]
  exact image_mem_map (hs.nhds hx)

theorem preimage_relOpen (ht : RelOpen t t') : RelOpen s (s ∩ f ⁻¹' t') := /-impl-/
  ht.preimage h.maps h.cont

theorem mono (hs : s' ⊆ s) (ht : t' ⊆ t) (hf : MapsTo f s' t') (hg : MapsTo g t' s') :
    HomeoOn s' t' f g := /-impl-/
  ⟨hf, hg, h.left.mono hs, h.right.mono ht, h.cont.mono hs, h.inv_cont.mono ht⟩

theorem restrict (hs : s' ⊆ s) : HomeoOn s' (f '' s') f g := /-impl-/
  of_left (h.left.mono hs) (h.cont.mono hs)
    (h.inv_cont.mono ((image_mono hs).trans h.maps.image_subset))

theorem restrict_inter (u : Set P) : HomeoOn (s ∩ u) (t ∩ g ⁻¹' u) f g := /-impl-/
  h.mono inter_subset_left inter_subset_left
    (fun _ hx => ⟨h.maps hx.1, show g _ ∈ u by rw [h.left hx.1]; exact hx.2⟩)
    (fun _ hy => ⟨h.inv_maps hy.1, hy.2⟩)

theorem restrict_preimage (ht : t' ⊆ t) : HomeoOn (s ∩ f ⁻¹' t') t' f g := /-impl-/ by
  have he := (h.symm.restrict_inter t').symm
  rwa [inter_eq_self_of_subset_right ht] at he

theorem congr {f' : P → Q} {g' : Q → P} (hf : EqOn f' f s) (hg : EqOn g' g t) :
    HomeoOn s t f' g' := /-impl-/
  ⟨h.maps.congr hf.symm, h.inv_maps.congr hg.symm,
    (h.left.congr_left h.maps hg.symm).congr_right hf.symm,
    (h.right.congr_left h.inv_maps hf.symm).congr_right hg.symm,
    h.cont.congr hf, h.inv_cont.congr hg⟩

end HomeoOn

variable {s t : Set P}

theorem thick_of_isOpen (hs : IsOpen s) : Thick s := /-impl-/ by
  rw [Thick, hs.interior_eq]
  exact subset_closure

theorem thick_univ : Thick (univ : Set P) := /-impl-/
  thick_of_isOpen isOpen_univ

theorem Thick.sandwich (hs : Thick s) (h : s ⊆ t) (h' : t ⊆ closure s) : Thick t := /-impl-/
  h'.trans ((closure_minimal hs isClosed_closure).trans
    (closure_mono (interior_mono h)))

theorem Thick.thick_closure (hs : Thick s) : Thick (closure s) := /-impl-/
  hs.sandwich subset_closure .rfl

theorem Thick.relOpen (hs : Thick s) (ht : RelOpen s t) : Thick t := /-impl-/ by
  intro x hx
  rw [mem_closure_iff_frequently]
  exact (((hs.frequently_interior (ht.mem hx)).and_eventually (ht.nhds hx)).mono
    (fun _ h => (ht.mem_interior_iff h.2).mpr h.1)).filter_mono nhdsWithin_le_nhds

theorem Thick.prod {u : Set Q} (hs : Thick s) (hu : Thick u) : Thick (s ×ˢ u) := /-impl-/ by
  rw [Thick, interior_prod_eq, closure_prod_eq]
  exact prod_mono hs hu

theorem Thick.homeomorph_image (hs : Thick s) (e : P ≃ₜ Q) : Thick (e '' s) := /-impl-/ by
  rw [Thick, ← e.image_interior, ← e.image_closure]
  exact image_mono hs

end topology

/-! ## Topology in charts -/

variable {d : ℕ} {P : Type} {k j m : ℕ∞}

namespace Chart

variable [TopologicalSpace P] {s : Set P}
  {c b a : Chart d P} {p : P} {x : X d}

namespace Valid

variable (hc : c.Valid s)
include hc

theorem subset : c.dom ⊆ s := /-impl-/
  hc.isOpen.subset

theorem mem (hp : p ∈ c.dom) : p ∈ s := /-impl-/
  hc.subset hp

theorem pt_mem (hx : x ∈ c.box) : c.pt x ∈ s := /-impl-/
  hc.mem (hc.inv_maps hx)

theorem dom_mem (hp : p ∈ c.dom) : c.dom ∈ 𝓝[s] p := /-impl-/
  hc.isOpen.nhds hp

theorem domain (hp : p ∈ c.dom) : 𝓝[c.dom] p = 𝓝[s] p := /-impl-/
  hc.isOpen.nhdsWithin_eq hp

theorem coord_map (hp : p ∈ c.dom) :
    Filter.map c.coord (𝓝[s] p) = 𝓝[c.box] (c.coord p) := /-impl-/ by
  rw [← hc.domain hp]
  exact hc.map_nhdsWithin hp

theorem pt_map (hx : x ∈ c.box) :
    Filter.map c.pt (𝓝[c.box] x) = 𝓝[s] (c.pt x) := /-impl-/ by
  rw [← hc.domain (hc.inv_maps hx)]
  exact hc.symm.map_nhdsWithin hx

theorem pt_map' (hp : p ∈ c.dom) :
    Filter.map c.pt (𝓝[c.box] (c.coord p)) = 𝓝[s] p := /-impl-/ by
  rw [hc.pt_map (hc.maps hp), hc.left hp]

theorem coord_tendsto (hp : p ∈ c.dom) :
    Tendsto c.coord (𝓝[s] p) (𝓝[c.box] (c.coord p)) := /-impl-/
  (hc.coord_map hp).le

theorem pt_tendsto (hx : x ∈ c.box) :
    Tendsto c.pt (𝓝[c.box] x) (𝓝[s] (c.pt x)) := /-impl-/
  (hc.pt_map hx).le

theorem pt_tendsto' (hp : p ∈ c.dom) :
    Tendsto c.pt (𝓝[c.box] (c.coord p)) (𝓝[s] p) := /-impl-/
  (hc.pt_map' hp).le

/-- Transfer an "eventually" goal or hypothesis to coordinates. -/
theorem eventually_iff (hp : p ∈ c.dom) {q : P → Prop} :
    (∀ᶠ p in 𝓝[s] p, q p) ↔ ∀ᶠ x in 𝓝[c.box] (c.coord p), q (c.pt x) := /-impl-/ by
  rw [← hc.pt_map' hp]; rfl

theorem continuousWithinAt_iff (hp : p ∈ c.dom) {Q : Type*} [TopologicalSpace Q] {f : P → Q} :
    ContinuousWithinAt f s p ↔
      ContinuousWithinAt (f ∘ c.pt) c.box (c.coord p) := /-impl-/ by
  rw [ContinuousWithinAt, ContinuousWithinAt, Function.comp_apply, hc.left hp,
    ← hc.pt_map' hp, tendsto_map'_iff]

theorem pt_relOpen {u : Set (X d)} (hu : RelOpen c.box u) :
    RelOpen s (c.pt '' u) := /-impl-/
  hc.isOpen.trans (hc.symm.image_relOpen hu)

theorem preimage_relOpen {u : Set P} (hu : RelOpen s u) :
    RelOpen c.box (c.box ∩ c.pt ⁻¹' u) := /-impl-/
  hu.preimage (fun _ => hc.pt_mem) hc.inv_cont

theorem overlap_relOpen (hb : b.Valid s) : RelOpen c.box (c.overlap b) := /-impl-/
  hc.preimage_relOpen hb.isOpen

theorem coord_mem_overlap (hp : p ∈ c.dom) (hp' : p ∈ b.dom) :
    c.coord p ∈ c.overlap b := /-impl-/
  ⟨hc.maps hp, show c.pt (c.coord p) ∈ _ by rwa [hc.left hp]⟩

theorem overlap_homeo (hb : b.Valid s) :
    HomeoOn (c.overlap b) (b.overlap c) (b.coord ∘ c.pt) (c.coord ∘ b.pt) := /-impl-/ by
  apply (hc.restrict_inter b.dom).symm.then_comp
  rw [inter_comm c.dom]
  exact hb.restrict_inter c.dom

theorem trans_tendsto (hb : b.Valid s) (hp : p ∈ c.dom) (hp' : p ∈ b.dom) :
    Tendsto (b.coord ∘ c.pt) (𝓝[c.box] (c.coord p)) (𝓝[b.box] (b.coord p)) := /-impl-/
  (hb.coord_tendsto hp').comp (hc.pt_tendsto' hp)

end Valid

theorem Valid.tendsto_iff
    {U : Set P} {p : P} {c : Chart d P} (hc : c.Valid U) (hp : p ∈ c.dom)
    {α : Type*} {l : Filter α} {f : α → P} :
    Tendsto f l (𝓝[U] p) ↔ (∀ᶠ i in l, f i ∈ c.dom) ∧
      Tendsto (c.coord ∘ f) l (𝓝 (c.coord p)) := /-impl-/ by
  refine ⟨fun h => ⟨h (hc.isOpen.nhds hp),
    ((hc.coord_tendsto hp).comp h).mono_right nhdsWithin_le_nhds⟩, ?_⟩
  rintro ⟨hm, ht⟩
  have ht' := tendsto_nhdsWithin_iff.mpr ⟨ht, hm.mono fun _ hi => hc.maps hi⟩
  exact ((hc.pt_tendsto' hp).comp ht').congr' (hm.mono fun _ hi => hc.left hi)

/-! ## Compatibility -/

/-- Compatibility germ, at a point in both domains. -/
structure CompatAt (c b : Chart d P) (k : ℕ∞) (p : P) : Prop where
  reg : CNearAt (max 1 k) (b.coord ∘ c.pt) c.box (c.coord p)
  eq : eJac c.box (b.coord ∘ c.pt) (c.coord p) = (b.jac p).mm (c.jac p).inv

omit [TopologicalSpace P] in
theorem Compat.compatAt (h : c.Compat b k) (hp : p ∈ c.dom) (hp' : p ∈ b.dom) :
    c.CompatAt b k p := /-impl-/
  ⟨(h p hp hp').1, (h p hp hp').2⟩

omit [TopologicalSpace P] in
theorem compat_of_compatAt (h : ∀ p ∈ c.dom, p ∈ b.dom → c.CompatAt b k p) :
    c.Compat b k := /-impl-/
  fun p hp hp' => ⟨(h p hp hp').reg, (h p hp hp').eq⟩

theorem Valid.refl (hc : c.Valid s) : c.Compat c k := /-impl-/ by
  intro p hp _
  have he : c.coord ∘ c.pt =ᶠ[𝓝[c.box] (c.coord p)] id :=
    hc.right.eqOn.eventuallyEq_nhdsWithin
  refine ⟨cNearAt_id.congr he, ?_⟩
  rw [eJac_congr he, eJac_id hc.thick (hc.maps hp), Mat.mm_inv (hc.det _ hp)]

namespace CompatAt

variable (h : c.CompatAt b k p)
include h

omit [TopologicalSpace P] in
theorem of_le (hj : j ≤ k) : c.CompatAt b j p := /-impl-/
  ⟨h.reg.of_le (max_le_max le_rfl hj), h.eq⟩

theorem trans (h' : b.CompatAt a k p)
    (hc : c.Valid s) (hb : b.Valid s) (hp : p ∈ c.dom) (hp' : p ∈ b.dom) :
    c.CompatAt a k p := /-impl-/ by
  have ht := hc.trans_tendsto hb hp hp'
  have hx := hc.maps hp
  have he : a.coord ∘ c.pt =ᶠ[𝓝[c.box] _] (a.coord ∘ b.pt) ∘ (b.coord ∘ c.pt) :=
    ((hc.pt_tendsto' hp).eventually (hb.dom_mem hp')).mono
      (fun _ hq => congrArg a.coord (hb.left hq).symm)
  refine ⟨(h'.reg.chain h.reg hx ht).congr he, ?_⟩
  have hk : 1 ≤ max 1 k := le_sup_left
  rw [eJac_congr he, (h'.reg.of_le hk).eJac_chain (h.reg.of_le hk) hc.thick hx ht, h.eq, h'.eq]
  rw [Mat.mm_assoc, ← Mat.mm_assoc (b.jac p).inv,
    Mat.inv_mm_self (hb.det _ hp'), Mat.one_mm]

-- begin internal

private theorem det (hc : c.Valid s) (hb : b.Valid s) (hp : p ∈ c.dom) (hp' : p ∈ b.dom) :
    (eJac c.box (b.coord ∘ c.pt) (c.coord p)).det ≠ 0 := by
  rw [h.eq, Mat.det_mm, Mat.det_inv]
  exact mul_ne_zero (hb.det _ hp') (inv_ne_zero (hc.det _ hp))

-- end internal

theorem symm (hc : c.Valid s) (hb : b.Valid s) (hp : p ∈ c.dom) (hp' : p ∈ b.dom) :
    b.CompatAt c k p := /-impl-/ by
  -- Regularity of the inverse transition follows by lifting
  -- through an immersion. Then use the chain rule.
  have ht := hb.trans_tendsto hc hp' hp
  have hy := hb.maps hp'
  have he : (b.coord ∘ c.pt) ∘ (c.coord ∘ b.pt) =ᶠ[𝓝[b.box] _] id :=
    (eventually_mem_set.mpr ((hb.overlap_relOpen hc).nhds (hb.coord_mem_overlap hp' hp))).mono
      (hb.overlap_homeo hc).left
  have hk : 1 ≤ max 1 k := le_sup_left
  have hr := h.reg.of_immersion hc.thick hy (Mat.mv_injective (h.det hc hb hp hp')) hk
    (congrArg c.coord (hb.left hp')) ht (cNearAt_id.congr he)
  refine ⟨hr, ?_⟩
  have hj := (h.reg.of_le hk).eJac_chain (hr.of_le hk) hb.thick hy ht
  rw [eJac_congr he, eJac_id hb.thick hy, h.eq] at hj
  rw [← Mat.inv_eq_right_inv hj.symm, Mat.inv_mm, Mat.inv_inv (hc.det _ hp)]

end CompatAt

namespace Compat

variable (h : c.Compat b k)
include h

section
omit [TopologicalSpace P]

theorem of_le (hj : j ≤ k) : c.Compat b j := /-impl-/
  compat_of_compatAt fun _ hp hp' => (h.compatAt hp hp').of_le hj

theorem max_one : c.Compat b (max 1 k) := /-impl-/ by
  unfold Compat
  rw [← max_assoc, max_self]
  exact h

theorem one : c.Compat b 1 := /-impl-/
  h.max_one.of_le le_sup_left

theorem near (hp : p ∈ c.dom) (hp' : p ∈ b.dom) :
    CNearAt k (b.coord ∘ c.pt) c.box (c.coord p) := /-impl-/
  (h.compatAt hp hp').reg.of_le le_sup_right

end

theorem symm (hc : c.Valid s) (hb : b.Valid s) : b.Compat c k := /-impl-/
  compat_of_compatAt fun _ hp hp' => (h.compatAt hp' hp).symm hc hb hp' hp

theorem near' (hc : c.Valid s) (hx : x ∈ c.overlap b) :
    CNearAt k (b.coord ∘ c.pt) c.box x := /-impl-/ by
  simpa only [hc.right hx.1] using h.near (hc.inv_maps hx.1) hx.2

theorem jac_box (hc : c.Valid s) (hx : x ∈ c.overlap b) :
    eJac c.box (b.coord ∘ c.pt) x = c.transJac b x := /-impl-/ by
  simpa only [transJac, hc.right hx.1] using (h.compatAt (hc.inv_maps hx.1) hx.2).eq

theorem overlap_near (hc : c.Valid s) :
    CNear k (b.coord ∘ c.pt) (c.overlap b) := /-impl-/
  fun _ hx => (h.near' hc hx).mono inter_subset_left

theorem overlap_jac (hc : c.Valid s) (hb : b.Valid s) (hx : x ∈ c.overlap b) :
    eJac (c.overlap b) (b.coord ∘ c.pt) x = c.transJac b x := /-impl-/
  (eJac_congr_set ((hc.overlap_relOpen hb).nhdsWithin_eq hx)).trans
    (h.jac_box hc hx)

/-- Interior is preserved by transitions (IFT). -/
theorem interior (hc : c.Valid s) (hb : b.Valid s)
    (hp : p ∈ c.dom) (hp' : p ∈ b.dom) (hi : c.coord p ∈ interior c.box) :
    b.coord p ∈ interior b.box := /-impl-/ by
  rw [mem_interior_iff_mem_nhds] at hi ⊢
  have hd := (h.compatAt hp hp').det hc hb hp hp'
  have hm := (h.one.near hp hp').map_nhds hc.thick (hc.maps hp) hd hi
  rw [← nhdsWithin_eq_nhds.mpr hi, Function.comp_apply, hc.left hp] at hm
  rw [← hm]
  exact hc.trans_tendsto hb hp hp' self_mem_nhdsWithin

end Compat

theorem Compat.transJac_reg (h : c.Compat b (k+1)) (hc : c.Valid s) (hb : b.Valid s) :
    CNear k (c.transJac b) (c.overlap b) := /-impl-/
  ((h.overlap_near hc).eJac_reg (hc.thick.relOpen (hc.overlap_relOpen hb))).congr
    (fun _ hx => (h.overlap_jac hc hb hx).symm)

theorem Valid.transJac_det (hc : c.Valid s) (hb : b.Valid s) (hx : x ∈ c.overlap b) :
    (c.transJac b x).det ≠ 0 := /-impl-/ by
  rw [transJac, Mat.det_mm, Mat.det_inv]
  exact mul_ne_zero (hb.det _ hx.2) (inv_ne_zero (hc.det _ (hc.inv_maps hx.1)))

end Chart

/-! ## Atlas -/

namespace Atlas

variable {M : Atlas d} {c b : Chart d M} {p : M}

theorem chart_spec_of_exists (h : ∃ c ∈ M.charts, p ∈ c.dom) :
    M.chart p ∈ M.charts ∧ p ∈ (M.chart p).dom := /-impl-/
  Classical.epsilon_spec h

namespace Good

variable (hM : M.Good k)
include hM

theorem of_le (hj : j ≤ k) : M.Good j := /-impl-/
  ⟨hM.cover, hM.valid, fun _ hc _ hb => (hM.compat hc hb).of_le hj⟩

theorem max_one : M.Good (max 1 k) := /-impl-/
  ⟨hM.cover, hM.valid, fun _ hc _ hb => (hM.compat hc hb).max_one⟩

theorem one : M.Good 1 := /-impl-/
  hM.max_one.of_le le_sup_left

theorem isChart (hc : c ∈ M.charts) : M.IsChart k c := /-impl-/
  ⟨hM.valid hc, fun _ hb => hM.compat hb hc, hM.compat hc⟩

theorem chart_mem (hp : p ∈ M.pts) : M.chart p ∈ M.charts := /-impl-/
  (chart_spec_of_exists (hM.cover p hp)).1

theorem chart_dom (hp : p ∈ M.pts) : p ∈ (M.chart p).dom := /-impl-/
  (chart_spec_of_exists (hM.cover p hp)).2

theorem chart_valid (hp : p ∈ M.pts) : (M.chart p).Valid M.pts := /-impl-/
  hM.valid (hM.chart_mem hp)

theorem chart_isChart (hp : p ∈ M.pts) : M.IsChart k (M.chart p) := /-impl-/
  hM.isChart (hM.chart_mem hp)

theorem exists_chart (hp : p ∈ M.pts) : ∃ c, M.IsChart k c ∧ p ∈ c.dom := /-impl-/
  ⟨_, hM.chart_isChart hp, hM.chart_dom hp⟩

end Good

namespace IsChart

variable (hc : M.IsChart k c)
include hc

theorem of_le (hj : j ≤ k) : M.IsChart j c := /-impl-/
  ⟨hc.toValid, fun _ hb => (hc.from_compat hb).of_le hj,
    fun _ hb => (hc.to_compat hb).of_le hj⟩

theorem max_one : M.IsChart (max 1 k) c := /-impl-/
  ⟨hc.toValid, fun _ hb => (hc.from_compat hb).max_one,
    fun _ hb => (hc.to_compat hb).max_one⟩

theorem one : M.IsChart 1 c := /-impl-/
  hc.max_one.of_le le_sup_left

theorem compat (hb : M.IsChart k b) (hM : M.Good m) : c.Compat b k := /-impl-/ by
  refine Chart.compat_of_compatAt fun p hp hp' => ?_
  obtain ⟨a, ha, hpa⟩ := hM.cover _ (hc.mem hp)
  exact ((hc.to_compat ha).compatAt hp hpa).trans ((hb.from_compat ha).compatAt hpa hp')
    hc.toValid (hM.valid ha) hp hpa

theorem interior_iff (hM : M.Good m) (hp : p ∈ c.dom) :
    M.Interior p ↔ c.coord p ∈ interior c.box := /-impl-/ by
  constructor
  · intro h
    obtain ⟨b, hb, hp'⟩ := hM.cover _ h.1
    exact (hc.from_compat hb).interior (hM.valid hb) hc.toValid hp' hp (h.2 hb hp')
  · exact fun hi => ⟨hc.mem hp, fun _ hb hp' =>
      (hc.to_compat hb).interior hc.toValid (hM.valid hb) hp hp' hi⟩

end IsChart

/-- Verify through one compatible chart at each point. -/
theorem isChart_of_local (hM : M.Good m) (hc : c.Valid M.pts)
    (h : ∀ p ∈ c.dom, ∃ b, M.IsChart k b ∧ p ∈ b.dom ∧ c.CompatAt b k p) :
    M.IsChart k c := /-impl-/ by
  have ht : ∀ a ∈ M.charts, c.Compat a k := by
    refine fun a ha => Chart.compat_of_compatAt fun p hp hp' => ?_
    obtain ⟨b, hb, hpb, hcb⟩ := h p hp
    exact hcb.trans ((hb.to_compat ha).compatAt hpb hp') hc hb.toValid hp hpb
  exact ⟨hc, fun _ ha => (ht _ ha).symm hc (hM.valid ha), ht⟩

theorem Open.interior (ho : M.Open) (hM : M.Good m) (hp : p ∈ M.pts) :
    M.Interior p := /-impl-/ by
  refine ⟨hp, fun c hc hcp => ?_⟩
  rw [(ho c hc).interior_eq]
  exact (hM.valid hc).maps hcp

-- begin internal

private theorem IsChart.open_of_interior (hc : M.IsChart k c) (hM : M.Good m)
    (hi : ∀ p ∈ M.pts, M.Interior p) : IsOpen c.box := by
  rw [← subset_interior_iff_isOpen]
  intro x hx
  rw [← hc.right hx]
  exact (hc.interior_iff hM (hc.inv_maps hx)).mp (hi _ (hc.pt_mem hx))

-- end internal

theorem IsChart.open_box (hc : M.IsChart k c) (hM : M.Good m) (ho : M.Open) :
    IsOpen c.box := /-impl-/
  hc.open_of_interior hM (fun _ => ho.interior hM)

theorem Interior.eventually (hi : M.Interior p) (hM : M.Good m) :
    ∀ᶠ q in 𝓝[M.pts] p, M.Interior q := /-impl-/ by
  obtain ⟨c, hc, hp⟩ := hM.exists_chart hi.1
  have he := (hc.coord_tendsto hp).mono_right nhdsWithin_le_nhds
  filter_upwards [hc.dom_mem hp, he (isOpen_interior.mem_nhds ((hc.interior_iff hM hp).mp hi))]
    with q hq hi
  exact (hc.interior_iff hM hq).mpr hi

theorem Good.frequently_interior (hM : M.Good m) (hp : p ∈ M.pts) :
    ∃ᶠ q in 𝓝[M.pts] p, M.Interior q := /-impl-/ by
  obtain ⟨c, hc, hp⟩ := hM.exists_chart hp
  apply (hc.pt_tendsto' hp).frequently
  refine (hc.thick.frequently_interior (hc.maps hp)).mono fun x hi => ?_
  have hx := interior_subset hi
  rwa [hc.interior_iff hM (hc.inv_maps hx), hc.right hx]

theorem Good.open_iff (hM : M.Good m) : M.Open ↔ ∀ p ∈ M.pts, M.Interior p := /-impl-/
  ⟨fun ho _ => ho.interior hM, fun hi _ hc => (hM.isChart hc).open_of_interior hM hi⟩

/-! ## Shrinking and reparametrizing -/

-- begin internal

private theorem shrink (hc : M.IsChart k c) (hM : M.Good m)
    {u : Set M} {v : Set (X d)}
    (hu : RelOpen c.dom u) (h : HomeoOn u v c.coord c.pt) :
    M.IsChart k {c with dom := u, box := v} := by
  have hv : RelOpen c.box v := h.image_eq ▸ hc.image_relOpen hu
  have hs : ({c with dom := u, box := v} : Chart d M).Valid M.pts :=
    ⟨h, hc.isOpen.trans hu, hc.thick.relOpen hv, fun _ hp => hc.det _ (hu.mem hp)⟩
  refine isChart_of_local hM hs fun p hp => ?_
  -- Transition to original chart has same data as transition to self.
  obtain ⟨hr, hj⟩ := hs.refl (k := k) p hp hp
  exact ⟨c, hc, hu.mem hp, hr, hj⟩

-- end internal

theorem IsChart.restrict (hc : M.IsChart k c) (hM : M.Good m)
    {s : Set M} (hs : RelOpen c.dom (c.dom ∩ s)) : M.IsChart k (c.sub s) := /-impl-/
  shrink hc hM hs (hc.restrict_inter s)

theorem IsChart.inner (hc : M.IsChart k c) (hM : M.Good m)
    {s : Set (X d)} (hs : RelOpen c.box (c.box ∩ s)) :
    M.IsChart k (c.inner s) := /-impl-/ by
  have h := hc.symm.restrict_inter s
  exact shrink hc hM (h.image_eq ▸ hc.symm.image_relOpen hs) h.symm

theorem Good.exists_chart_in (hM : M.Good k) (hp : p ∈ M.pts)
    {s : Set M} (hs : s ∈ 𝓝[M.pts] p) :
    ∃ c, M.IsChart k c ∧ p ∈ c.dom ∧ c.dom ⊆ s := /-impl-/ by
  obtain ⟨u, hu, hpu, hus⟩ := exists_relOpen hp hs
  obtain ⟨c, hc, hpc⟩ := hM.exists_chart hp
  exact ⟨_, hc.restrict hM (hu.restrict hc.subset), ⟨hpc, hpu⟩, fun _ hx => hus hx.2⟩

/-- Reparametrizing by a diffeomorphism onto a relatively open set. -/
theorem IsChart.reparam (hc : M.IsChart k c) (hM : M.Good m)
    {s : Set (X d)} {φ ψ : X d → X d} (hs : Thick s)
    (ho : RelOpen c.box (φ '' s))
    (he : HomeoOn s (φ '' s) φ ψ)
    (hφ : CNear (max 1 k) φ s)
    (hd : ∀ x ∈ s, (eJac s φ x).det ≠ 0) :
    M.IsChart k (c.reparam s φ ψ) := /-impl-/ by
  have hh := (hc.toHomeoOn.restrict_preimage ho.subset).then_comp he.symm
  apply isChart_of_local hM
  · refine ⟨hh, hc.isOpen.trans (hc.toHomeoOn.preimage_relOpen ho), hs, fun p hp => ?_⟩
    dsimp only [Chart.reparam]
    rw [Mat.det_mm, Mat.det_inv]
    exact mul_ne_zero (inv_ne_zero (hd _ (hh.maps hp))) (hc.det p hp.1)
  · intro p hp
    have hx : ψ (c.coord p) ∈ s := hh.maps hp
    have heq : c.coord ∘ (c.reparam s φ ψ).pt =ᶠ[𝓝[s] (ψ (c.coord p))] φ :=
      eventually_nhdsWithin_of_forall fun _ hy => hc.right (ho.mem (he.maps hy))
    refine ⟨c, hc, hp.1, (hφ _ hx).congr heq, (eJac_congr heq).trans ?_⟩
    dsimp only [Chart.reparam]
    rw [Mat.inv_mm, Mat.inv_inv (hd _ hx), ← Mat.mm_assoc,
      Mat.mm_inv (hc.det p hp.1), Mat.one_mm]

/-- Simpler criterion for open boxes. -/
theorem IsChart.reparam_open (hc : M.IsChart k c) (hM : M.Good m)
    {s : Set (X d)} {φ ψ : X d → X d} (hs : IsOpen s)
    (hm : MapsTo φ s c.box)
    (hl : LeftInvOn ψ φ s)
    (hφ : COn (max 1 k) φ s)
    (hd : ∀ x ∈ s, (jac φ x).det ≠ 0) :
    M.IsChart k (c.reparam s φ ψ) := /-impl-/ by
  have ht := thick_of_isOpen hs
  have hn := hφ.cNear
  have hk : 1 ≤ max 1 k := le_sup_left
  have hd' x (hx : x ∈ s) : (eJac s φ x).det ≠ 0 := by
    have ha := ((hn x hx).of_le hk).cAt (hs.mem_nhds hx)
    rw [eJac_of_cAt ht hx ha]
    exact hd x hx
  have he x (hx : x ∈ s) : Filter.map φ (𝓝[s] x) = 𝓝 (φ x) := by
    rw [hs.nhdsWithin_eq hx]
    exact ((hn x hx).of_le hk).map_nhds ht hx (hd' x hx) (hs.mem_nhds hx)
  have ho : IsOpen (φ '' s) := by
    rw [isOpen_iff_mem_nhds]
    rintro _ ⟨x, hx, rfl⟩
    rw [← he x hx]
    exact image_mem_map self_mem_nhdsWithin
  refine hc.reparam hM ht (relOpen_of_open ho hm.image_subset) ?_ hn hd'
  refine HomeoOn.of_left hl hn.continuousOn ?_
  rintro _ ⟨x, hx, rfl⟩
  apply ContinuousAt.continuousWithinAt
  rw [ContinuousAt, hl hx, ← he x hx, tendsto_map'_iff]
  exact (tendsto_id'.mpr nhdsWithin_le_nhds).congr' hl.eqOn.eventuallyEq_nhdsWithin.symm

end Atlas

namespace Chart

variable {c : Chart d P}

section
variable (c) (s : Set P)

@[simp] theorem sub_dom : (c.sub s).dom = c.dom ∩ s := rfl
@[simp] theorem sub_box : (c.sub s).box = c.box ∩ c.pt ⁻¹' s := rfl
@[simp] theorem sub_coord : (c.sub s).coord = c.coord := rfl
@[simp] theorem sub_pt : (c.sub s).pt = c.pt := rfl
@[simp] theorem sub_jac : (c.sub s).jac = c.jac := rfl

end

section
variable (c) (s : Set (X d))

@[simp] theorem inner_dom : (c.inner s).dom = c.dom ∩ c.coord ⁻¹' s := rfl
@[simp] theorem inner_box : (c.inner s).box = c.box ∩ s := rfl
@[simp] theorem inner_coord : (c.inner s).coord = c.coord := rfl
@[simp] theorem inner_pt : (c.inner s).pt = c.pt := rfl
@[simp] theorem inner_jac : (c.inner s).jac = c.jac := rfl

end

end Chart

end OAI.MathematicalPhysics.VacuumCollapse.StableAttractors
