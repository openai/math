module

public import OAI.AlgebraicGeometry.Langlands.Betti.Window

/-!
Local isomorphisms of plot spaces.
-/

@[expose] public section
noncomputable section
namespace OAI.AlgebraicGeometry.Langlands.Betti

open Filter Topology Set
variable {X Y Z : Type} [TopologicalSpace X] [PlotSpace X]
  [TopologicalSpace Y] [PlotSpace Y]
  [TopologicalSpace Z] [PlotSpace Z]
  {x : X} {f f' : X → Y} {g : Y → Z}

namespace Window
variable (e : Window X Y) {s : Set X}

def restrict (hs : IsOpen s) : Window X Y where
  toOpenPartialHomeomorph := e.restrOpen s hs
  holoAt _ hx := e.holoAt hx.1
  holoAt_symm _ hy := e.holoAt_symm hy.1

lemma restrict_val (hs : IsOpen s) :
    (e.restrict hs).toOpenPartialHomeomorph = e.restrOpen s hs := rfl

lemma restrict_source (hs : IsOpen s) :
    (e.restrict hs).source = e.source ∩ s := rfl

lemma restrict_target (hs : IsOpen s) :
    (e.restrict hs).target = e.target ∩ e.symm ⁻¹' s := rfl

def global (e : X ≃ₜ Y) (h : Holo e) (h' : Holo e.symm) : Window X Y :=
  ⟨e.toOpenPartialHomeomorph, fun _ _ => h.holoAt, fun _ _ => h'.holoAt⟩

/-- The window defined by an open subtype. -/
def inclusion [Nonempty s] (hs : IsOpen s) : Window s X where
  toOpenPartialHomeomorph := hs.isOpenEmbedding_subtypeVal.toOpenPartialHomeomorph _
  holoAt _ _ := holo_val.holoAt
  holoAt_symm _ hy := holoAt_subtype_iff.mpr (holo_id.holoAt.congr
    (EventuallyEq.symm (OpenPartialHomeomorph.eventually_right_inverse _ hy)))

lemma inclusion_coe [Nonempty s] (hs : IsOpen s) :
    (inclusion hs : s → X) = Subtype.val := rfl

lemma inclusion_source [Nonempty s] (hs : IsOpen s) :
    (inclusion hs).source = univ := rfl

lemma inclusion_target [Nonempty s] (hs : IsOpen s) :
    (inclusion hs).target = s := by
  simp [inclusion]

end Window

lemma localIso_val {s : Set X} (hs : IsOpen s) :
    LocalIso (Subtype.val : s → X) := by
  intro x
  let : Nonempty s := ⟨x⟩
  exact ⟨Window.inclusion hs, trivial, EventuallyEq.rfl⟩

lemma Nice.of_opens [Nice X] {s : Set X} (hs : IsOpen s) : Nice s :=
  (localIso_val hs).nice

lemma PureDim.of_opens (n) [PureDim X n] {s : Set X} (hs : IsOpen s) :
    PureDim s n :=
  (localIso_val hs).pureDim n

/-- Biholomorphic near x. -/
def IsoAt (f : X → Y) (x : X) : Prop :=
  ∃ e : Window X Y, x ∈ e.source ∧ f =ᶠ[𝓝 x] e

lemma localIso_iff : LocalIso f ↔ ∀ x, IsoAt f x := Iff.rfl

lemma LocalIso.isoAt (hf : LocalIso f) : IsoAt f x := hf x

lemma Window.isoAt (e : Window X Y) (hx : x ∈ e.source) : IsoAt e x :=
  ⟨e, hx, EventuallyEq.rfl⟩

namespace IsoAt

lemma congr (hf : IsoAt f x) (h : f =ᶠ[𝓝 x] f') : IsoAt f' x :=
  let ⟨e, hx, he⟩ := hf; ⟨e, hx, h.symm.trans he⟩

lemma holoAt (hf : IsoAt f x) : HoloAt f x :=
  let ⟨e, hx, he⟩ := hf; (e.holoAt hx).congr he.symm

lemma eventually (hf : IsoAt f x) : ∀ᶠ y in 𝓝 x, IsoAt f y := by
  obtain ⟨e, hx, he⟩ := hf
  filter_upwards [e.open_source.mem_nhds hx, eventually_eventually_nhds.mpr he]
    with y hy he'
  exact ⟨e, hy, he'⟩

lemma map_nhds (hf : IsoAt f x) : Filter.map f (𝓝 x) = 𝓝 (f x) := by
  obtain ⟨e, hx, he⟩ := hf
  rw [map_congr he, he.self_of_nhds, e.map_nhds_eq hx]

lemma comp (hg : IsoAt g (f x)) (hf : IsoAt f x) : IsoAt (g ∘ f) x := by
  obtain ⟨e, hx, he⟩ := hf
  rw [he.self_of_nhds] at hg
  obtain ⟨d, hd, h⟩ := hg
  refine ⟨e.trans d, ?_, ?_⟩
  · rw [Window.trans_source]
    exact ⟨hx, hd⟩
  exact (he.fun_comp g).trans ((e.holoAt hx).continuousAt.eventually h)

lemma comp_iff (hf : IsoAt f x) :
    IsoAt (g ∘ f) x ↔ IsoAt g (f x) := by
  refine ⟨fun h => ?_, fun hg => hg.comp hf⟩
  obtain ⟨e, hx, he⟩ := hf
  have he' := h.congr (he.fun_comp g)
  rw [he.self_of_nhds]
  conv at he' => arg 2; rw [← e.left_inv hx]
  exact (he'.comp (e.flip.isoAt (e.map_source hx))).congr
    ((show (e ∘ e.symm) =ᶠ[𝓝 (e x)] id from
      e.eventually_right_inverse (e.map_source hx)).fun_comp g)

lemma holo_of_comp (hg : IsoAt g (f x)) (hf : ContinuousAt f x)
    (h : HoloAt (g ∘ f) x) : HoloAt f x := by
  obtain ⟨e, hx, he⟩ := hg
  have h' : HoloAt (e ∘ f) x := h.congr (hf.eventually he)
  exact ((e.holoAt_symm (e.map_source hx)).comp (f := e ∘ f) h').congr
    (hf.eventually (e.eventually_left_inverse hx))

lemma of_comp (hg : IsoAt g (f x)) (hf : ContinuousAt f x)
    (h : IsoAt (g ∘ f) x) : IsoAt f x := by
  obtain ⟨e, hx, he⟩ := hg
  have h' : IsoAt (e ∘ f) x := h.congr (hf.eventually he)
  exact ((e.flip.isoAt (e.map_source hx)).comp (f := e ∘ f) h').congr
    (hf.eventually (e.eventually_left_inverse hx))

/-- A local inverse pair gives a local isomorphism. -/
lemma of_inverse {g : Y → X} (hf : HoloAt f x) (hg : HoloAt g (f x))
    (hl : g ∘ f =ᶠ[𝓝 x] id) (hr : f ∘ g =ᶠ[𝓝 (f x)] id) :
    IsoAt f x := by
  obtain ⟨s, hs, so, hx⟩ := mem_nhds_iff.mp (hf.eventually.and hl)
  obtain ⟨t, ht, to', hy⟩ := mem_nhds_iff.mp (hg.eventually.and hr)
  let e : Window X Y := {
    toFun := f
    invFun := g
    source := s ∩ f ⁻¹' t
    target := t ∩ g ⁻¹' s
    map_source' z hz := by
      refine ⟨hz.2, ?_⟩
      exact mem_preimage.mpr ((show g (f z) = z from (hs hz.1).2).symm ▸ hz.1)
    map_target' z hz := by
      refine ⟨hz.2, ?_⟩
      exact mem_preimage.mpr ((show f (g z) = z from (ht hz.1).2).symm ▸ hz.1)
    left_inv' _ hz := (hs hz.1).2
    right_inv' _ hz := (ht hz.1).2
    open_source := isOpen_iff_mem_nhds.mpr fun z hz => inter_mem
      (so.mem_nhds hz.1)
      ((hs hz.1).1.continuousAt (to'.mem_nhds hz.2))
    open_target := isOpen_iff_mem_nhds.mpr fun z hz => inter_mem
      (to'.mem_nhds hz.1)
      ((ht hz.1).1.continuousAt (so.mem_nhds hz.2))
    continuousOn_toFun _ hz := (hs hz.1).1.continuousAt.continuousWithinAt
    continuousOn_invFun _ hz := (ht hz.1).1.continuousAt.continuousWithinAt
    holoAt _ hz := (hs hz.1).1
    holoAt_symm _ hz := (ht hz.1).1 }
  exact ⟨e, ⟨hx,hy⟩, EventuallyEq.rfl⟩

end IsoAt

/-- Manifolds are locally compact. -/
scoped instance (priority := 90) [Nice X] : WeaklyLocallyCompactSpace X where
  exists_compact_mem_nhds x := by
    obtain ⟨n, e, hx⟩ := Nice.patch x
    obtain ⟨K, hK, hz, hs⟩ := exists_compact_subset e.open_source (e.map_target hx)
    refine ⟨_, hK.image_of_continuousOn (e.continuousOn.mono hs), ?_⟩
    filter_upwards [(e.holoAt_symm hx).continuousAt (mem_interior_iff_mem_nhds.mp hz),
      e.eventually_right_inverse hx]
      with y hy hey using ⟨_, hy, hey⟩

end OAI.AlgebraicGeometry.Langlands.Betti
