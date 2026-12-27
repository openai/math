module

public import Mathlib.Topology.IsLocalHomeomorph

/-! Unbundled local homeomorphisms at a point. -/

@[expose] public section

noncomputable section

namespace OAI.NumberTheory.BirchSwinnertonDyer

open Filter Set Topology

namespace BSD.Plate

variable {X Y Z W : Type*} [TopologicalSpace X] [TopologicalSpace Y]
  [TopologicalSpace Z] [TopologicalSpace W]

/-- A two-sided inverse condition on germs at `x` and `f x`. Usually one also
has continuity conditions (`LocalHomeo`, `LocalIso`). -/
structure NearInv (f : X → Y) (g : Y → X) (x : X) : Prop where
  left : g ∘ f =ᶠ[𝓝 x] id
  right : f ∘ g =ᶠ[𝓝 (f x)] id

/-- `f` and `g` are inverse homeomorphisms between some open neighborhoods of
`x` and `f x`. -/
structure LocalHomeo (f : X → Y) (g : Y → X) (x : X) : Prop extends NearInv f g x where
  cont : ∀ᶠ z in 𝓝 x, ContinuousAt f z
  cont_inv : ∀ᶠ z in 𝓝 (f x), ContinuousAt g z

variable {f f' : X → Y} {g g' : Y → X} {p : Y → Z} {q : Z → Y} {x : X}

theorem NearInv.eq (h : NearInv f g x) : g (f x) = x :=
  h.left.self_of_nhds

theorem NearInv.symm (h : NearInv f g x) : NearInv g f (f x) :=
  ⟨h.right, by rw [h.eq]; exact h.left⟩

namespace LocalHomeo

theorem continuousAt (h : LocalHomeo f g x) : ContinuousAt f x := h.cont.self_of_nhds

theorem symm (h : LocalHomeo f g x) : LocalHomeo g f (f x) :=
  ⟨h.toNearInv.symm, h.cont_inv, by rw [h.eq]; exact h.cont⟩

theorem symm_tendsto (h : LocalHomeo f g x) : Tendsto g (𝓝 (f x)) (𝓝 x) := by
  simpa only [ContinuousAt, h.eq] using h.symm.continuousAt

theorem eventually (h : LocalHomeo f g x) : ∀ᶠ z in 𝓝 x, LocalHomeo f g z := by
  filter_upwards [eventually_eventually_nhds.mpr h.left,
    h.continuousAt.eventually (eventually_eventually_nhds.mpr h.right),
    eventually_eventually_nhds.mpr h.cont,
    h.continuousAt.eventually (eventually_eventually_nhds.mpr h.cont_inv)]
    with _ hl hr hc hd
  exact ⟨⟨hl, hr⟩, hc, hd⟩

theorem eventually_iff (h : LocalHomeo f g x) {P : Y → Prop} :
    (∀ᶠ y in 𝓝 (f x), P y) ↔ (∀ᶠ z in 𝓝 x, P (f z)) := by
  refine ⟨h.continuousAt.eventually, fun H => ?_⟩
  filter_upwards [h.symm_tendsto.eventually H, h.right] with y hy he
  change f (g y) = y at he
  rwa [he] at hy

theorem map_nhds_eq (h : LocalHomeo f g x) : (𝓝 x).map f = 𝓝 (f x) :=
  Filter.ext fun s => (h.eventually_iff (P := (· ∈ s))).symm

theorem refl (x : X) : LocalHomeo id id x :=
  ⟨⟨.rfl, .rfl⟩, .of_forall (fun _ => continuousAt_id), .of_forall (fun _ => continuousAt_id)⟩

theorem trans (h : LocalHomeo f g x) (k : LocalHomeo p q (f x)) :
    LocalHomeo (p ∘ f) (g ∘ q) x := by
  refine ⟨⟨?_, ?_⟩, ?_, ?_⟩
  · filter_upwards [h.continuousAt.eventually k.left, h.left] with z hz hy
    exact (congrArg g hz).trans hy
  · filter_upwards [k.symm_tendsto.eventually h.right, k.right] with z hz hy
    exact (congrArg p hz).trans hy
  · filter_upwards [h.continuousAt.eventually k.cont, h.cont] with _ hk hh using hk.comp hh
  · filter_upwards [k.symm_tendsto.eventually h.cont_inv, k.cont_inv] with _ hh hk using hh.comp hk

theorem congr (h : LocalHomeo f g x) (hf : f =ᶠ[𝓝 x] f') (hg : g =ᶠ[𝓝 (f x)] g') :
    LocalHomeo f' g' x := by
  refine ⟨⟨?_, ?_⟩, ?_, ?_⟩
  · filter_upwards [hf, h.continuousAt.eventually hg, h.left] with z h1 h2 h3
    change g' (f' z) = z
    rwa [← h1, ← h2]
  · rw [← hf.eq_of_nhds]
    filter_upwards [hg, h.symm_tendsto.eventually hf, h.right] with z h1 h2 h3
    change f' (g' z) = z
    rwa [← h1, ← h2]
  · filter_upwards [eventually_eventually_nhds.mpr hf, h.cont] with _ h1 h2
    exact h2.congr h1
  · rw [← hf.eq_of_nhds]
    filter_upwards [eventually_eventually_nhds.mpr hg, h.cont_inv] with _ h1 h2
    exact h2.congr h1

theorem prod (h : LocalHomeo f g x) {a : Z → W} {b : W → Z} {z : Z}
    (k : LocalHomeo a b z) :
    LocalHomeo (Prod.map f a) (Prod.map g b) (x, z) := by
  refine ⟨⟨?_, ?_⟩, ?_, ?_⟩
  · filter_upwards [continuousAt_fst.eventually h.left,
      continuousAt_snd.eventually k.left] with _ hl hr using Prod.ext hl hr
  · filter_upwards [continuousAt_fst.eventually h.right,
      continuousAt_snd.eventually k.right] with _ hl hr using Prod.ext hl hr
  · filter_upwards [continuousAt_fst.eventually h.cont,
      continuousAt_snd.eventually k.cont] with _ hl hr using hl.prodMap hr
  · filter_upwards [continuousAt_fst.eventually h.cont_inv,
      continuousAt_snd.eventually k.cont_inv] with _ hl hr using hl.prodMap hr

/-- The germ of any left inverse is unique (no continuity required). -/
theorem symm_eq (h : LocalHomeo f g x) (h' : g' ∘ f =ᶠ[𝓝 x] id) :
    g =ᶠ[𝓝 (f x)] g' :=
  h.eventually_iff.mpr (h.left.trans h'.symm)

/-- A continuous local section with the correct center also represents the inverse germ. -/
theorem symm_eq_of_right (h : LocalHomeo f g x) (hg : Tendsto g' (𝓝 (f x)) (𝓝 x))
    (h' : f ∘ g' =ᶠ[𝓝 (f x)] id) :
    g =ᶠ[𝓝 (f x)] g' := by
  filter_upwards [hg.eventually h.left, h'] with y h1 h2
  exact (congrArg g h2.symm).trans h1

/-- Realize the germs by an open partial homeomorphism; control its source and target. -/
theorem exists_sub (h : LocalHomeo f g x) {s : Set X} {t : Set Y}
    (hs : s ∈ 𝓝 x) (ht : t ∈ 𝓝 (f x)) :
    ∃ e : OpenPartialHomeomorph X Y, x ∈ e.source ∧ f = ⇑e ∧ g = ⇑e.symm ∧
      e.source ⊆ s ∧ e.target ⊆ t := by
  obtain ⟨u, hu, huo, hux⟩ := mem_nhds_iff.mp <| inter_mem hs (h.cont.and h.left)
  obtain ⟨v, hv, hvo, hvx⟩ := mem_nhds_iff.mp <| inter_mem ht (h.cont_inv.and h.right)
  have cu : ContinuousOn f u := fun _ hx => (hu hx).2.1.continuousWithinAt
  have cv : ContinuousOn g v := fun _ hx => (hv hx).2.1.continuousWithinAt
  have lu : ∀ a ∈ u, g (f a) = a := fun _ hx => (hu hx).2.2
  have lv : ∀ a ∈ v, f (g a) = a := fun _ hx => (hv hx).2.2
  let e : OpenPartialHomeomorph X Y := {
    toFun := f
    invFun := g
    source := u ∩ f ⁻¹' v
    target := v ∩ g ⁻¹' u
    map_source' a ha := ⟨ha.2, show g (f a) ∈ u from (lu a ha.1).symm ▸ ha.1⟩
    map_target' a ha := ⟨ha.2, show f (g a) ∈ v from (lv a ha.1).symm ▸ ha.1⟩
    left_inv' _ ha := lu _ ha.1
    right_inv' _ ha := lv _ ha.1
    open_source := cu.isOpen_inter_preimage huo hvo
    open_target := cv.isOpen_inter_preimage hvo huo
    continuousOn_toFun := cu.mono inter_subset_left
    continuousOn_invFun := cv.mono inter_subset_left
  }
  exact ⟨e, ⟨hux, hvx⟩, rfl, rfl, fun _ hx => (hu hx.1).1, fun _ hx => (hv hx.1).1⟩

theorem exists_openPartialHomeomorph (h : LocalHomeo f g x) :
    ∃ e : OpenPartialHomeomorph X Y, x ∈ e.source ∧ f = ⇑e ∧ g = ⇑e.symm := by
  obtain ⟨e, hx, rfl, rfl, -⟩ := h.exists_sub univ_mem univ_mem
  exact ⟨e, hx, rfl, rfl⟩

theorem of_openPartialHomeomorph (e : OpenPartialHomeomorph X Y) (hx : x ∈ e.source) :
    LocalHomeo e e.symm x := by
  have hs : ∀ᶠ z in 𝓝 x, z ∈ e.source := e.open_source.mem_nhds hx
  have ht : ∀ᶠ z in 𝓝 (e x), z ∈ e.target := e.open_target.mem_nhds (e.map_source hx)
  exact ⟨⟨hs.mono (fun _ => e.left_inv), ht.mono (fun _ => e.right_inv)⟩,
    hs.mono (fun _ => e.continuousAt), ht.mono (fun _ => e.symm.continuousAt)⟩

theorem of_homeomorph (e : X ≃ₜ Y) (x : X) :
    LocalHomeo e e.symm x :=
  of_openPartialHomeomorph e.toOpenPartialHomeomorph (mem_univ _)

theorem of_isLocalHomeomorph (hf : IsLocalHomeomorph f) (x : X) :
    LocalHomeo f (hf.localInverseAt x) x := by
  have h := of_openPartialHomeomorph (hf.localInverseAt x).symm
    (x := x) hf.self_mem_localInverseAt_target
  rwa [hf.localInverseAt_symm] at h

theorem isLocalHomeomorph (h : ∀ x, ∃ g, LocalHomeo f g x) :
    IsLocalHomeomorph f := by
  intro x
  obtain ⟨g, hg⟩ := h x
  obtain ⟨e, hx, hf, -⟩ := hg.exists_openPartialHomeomorph
  exact ⟨e, hx, hf⟩

end LocalHomeo

end OAI.NumberTheory.BirchSwinnertonDyer.BSD.Plate
