module

public import OAI.AlgebraicGeometry.Langlands.Berk.Punctured
public import OAI.AlgebraicGeometry.Langlands.Affinoid.IsDom.Descent

/-! # Transporting good charts -/

@[expose] public section

noncomputable section
open Set Filter Topology

namespace OAI.AlgebraicGeometry.Langlands.Berk

open NumberTheory.Langlands

variable {K : Type} [NontriviallyNormedField K] [IsUltrametricDist K] [CompleteSpace K]
  {A : Type} [NormedCommRing A] [NormedAlgebra K A] [IsUltrametricDist A] [CompleteSpace A]
  [Affinoid K A]
  {B : Type} [NormedCommRing B] [NormedAlgebra K B] [IsUltrametricDist B] [CompleteSpace B]
  [Affinoid K B]

omit [CompleteSpace K] in
private theorem admissible_restrict {S T : Study K} (h : S.Admissible)
    (hs : T.region ⊆ S.region)
    (he : ∀ y ∈ T.region, T.germ y = S.germ y) : T.Admissible := by
  let move (c : S.Star) (hc : c.dom.set ⊆ T.region) : T.Star := { c with
    region := hc
    reg_z := fun y hy => he y (hc hy) ▸ c.reg_z y hy
    reg_u := fun y hy => he y (hc hy) ▸ c.reg_u y hy }
  intro y hy
  have h' := h y (hs hy)
  have ht := T.isOpen_region.mem_nhds hy
  constructor
  · intro s hs V hV
    rw [he y hy] at hs
    obtain ⟨c,hc,hm,hf⟩ := h'.approx s hs _ (inter_mem hV ht)
    exact ⟨move c (hm.trans inter_subset_right),hc, hm.trans inter_subset_left,hf⟩
  · intro V hV
    obtain ⟨b,hb,hm,hx⟩ := h'.expand _ (inter_mem hV ht)
    refine ⟨b,hb,hm.trans inter_subset_left,fun W hW hs => ?_⟩
    obtain ⟨c,hc,hf⟩ := hx _ (hW.inter T.isOpen_region)
      (subset_inter hs (hm.trans inter_subset_right))
    exact ⟨move c (hc.trans inter_subset_right), hc.trans inter_subset_left,hf⟩

variable [IsAlgClosed K]

variable (K) in
/-- This point has a good chart. -/
def Bright (x : Berk A) : Prop :=
  ∃ c : Chart K A, x ∈ c.e.target ∧ c.study.Admissible ∧
    ∀ y ∈ c.e.source, c.e y ≠ x → c.RigidAt y

private theorem bright_transport
    (e : OpenPartialHomeomorph (Berk A) (Berk B))
    (l : (A →ₐ[K] K) → (B →ₐ[K] K)) (r : (B →ₐ[K] K) → (A →ₐ[K] K))
    (hl : ∀ z, pt z ∈ e.source → e (pt z) = pt (l z))
    (hr : ∀ z, pt z ∈ e.target → e.symm (pt z) = pt (r z))
    (hh : ∀ y ∈ e.source, ∀ u, HarmAt (e y) u ↔ HarmAt y (u ∘ l))
    (hg : ∀ y ∈ e.source, ∀ u, RegAt (e y) u ↔ RegAt y (u ∘ l))
    (hinge : PuncturedCurves.Hinge K e)
    {y} (hy : y ∈ e.source) (hb : Bright K y) : Bright K (e y) := by
  obtain ⟨c,hc,h,rig⟩ := hb
  let d : Chart K B := {
    e := c.e.trans e
    point := l ∘ c.point
    coord := c.coord ∘ r
    map_pt := fun {z} hz => by
      have hs : c.e (BLine.pt z) ∈ e.source := hz.2
      change e (c.e _) = _
      rw [c.map_pt hz.1] at hs ⊢
      exact hl _ hs
    symm_pt := fun {z} hz => by
      have hs : e.symm (pt z) ∈ c.e.target := hz.2
      change c.e.symm (e.symm _) = _
      rw [hr z hz.1] at hs ⊢
      exact c.symm_pt hs
    harm_iff := fun hx => (hh _ hx.2 _).trans (c.harm_iff hx.1) }
  refine ⟨d,⟨e.map_source hy,?_⟩, admissible_restrict h (fun _ ht => ht.1) ?_,
    hinge.rigid rig rfl⟩
  · change e.symm (e y) ∈ c.e.target
    rwa [e.left_inv hy]
  · intro x hx
    ext f
    let u := f ∘ d.coord
    have hp : u ∘ d.point =ᶠ[x.cn] f := by
      filter_upwards [d.source_cn hx] with z hz
      simp [u,d.coord_point hz]
    have hr : u ∘ d.point ∈ d.study.germ x ↔ u ∘ d.point ∈ c.study.germ x :=
      (d.reg_iff hx).symm.trans ((hg _ hx.2 _).trans (c.reg_iff hx.1))
    exact ⟨fun hf => c.study.germ_congr hx.1
        (hr.mp (d.study.germ_congr hx hf hp.symm)) hp,
      fun hf => d.study.germ_congr hx
        (hr.mpr (c.study.germ_congr hx.1 hf hp.symm)) hp⟩

open Affinoid

theorem bright_dom {U : Set (Berk A)} {f : A →ₐ[K] B} (h : IsDom U f) {y : Berk B}
    (hy : U ∈ 𝓝 (map f y)) : Bright K (map f y) ↔ Bright K y := by
  classical
  let g x := if hx : x ∈ U then (h.surj hx).choose else y
  have hg (x) (hx : x ∈ interior U) : map f (g x) = x := by
    rw [show g x = _ from dite_eq_left (interior_subset hx)]
    exact (h.surj (interior_subset hx)).choose_spec
  have hem := h.isClosedEmbedding.isEmbedding
  let e : OpenPartialHomeomorph (Berk B) (Berk A) := {
    toFun := map f
    invFun := g
    source := map f ⁻¹' (interior U)
    target := interior U
    open_source := isOpen_interior.preimage hem.continuous
    open_target := isOpen_interior
    left_inv' := fun x hx => h.injective (hg _ hx)
    right_inv' := hg
    map_source' := fun _ hx => hx
    map_target' := fun x hx => by simpa [hg x hx]
    continuousOn_toFun := hem.continuous.continuousOn
    continuousOn_invFun := hem.continuousOn_iff.mpr (continuousOn_id.congr hg) }
  obtain ⟨l,hl⟩ := h.rev_pt_exists y
  let p (z : B →ₐ[K] K) := z.comp f
  have hp (z) (_ : pt z ∈ e.source) : e (pt z) = pt (p z) := map_pt ..
  have hq (z) (hz : pt z ∈ e.target) : e.symm (pt z) = pt (l z) :=
    h.injective <| by rw [show e.symm _ = g _ from rfl,hg _ hz,map_pt,hl z (interior_subset hz)]
  have hlp (z : B →ₐ[K] K) : l (z.comp f) = z := by
    have hm := h.mem (pt z)
    rw [map_pt] at hm
    exact pt_injective <| h.injective <| by rw [map_pt,map_pt,hl _ hm]
  have hinge : PuncturedCurves.Hinge K e := PuncturedCurves.Hinge.dom h rfl
  have hy' : y ∈ e.source := mem_interior_iff_mem_nhds.mpr hy
  constructor
  · intro hb
    rw [← e.left_inv hy']
    refine bright_transport e.symm l p hq hp ?_ ?_ hinge.symm (e.map_source hy') hb
    · intro x hx u
      have hs := mem_interior_iff_mem_nhds.mp
        (show map f (g x) ∈ interior U from e.map_target hx)
      simpa only [hg x hx, Function.comp_apply, hlp] using!
        (h.harm_iff hs (u := u ∘ l)).symm
    · intro x hx u
      have hs := mem_interior_iff_mem_nhds.mp
        (show map f (g x) ∈ interior U from e.map_target hx)
      simpa only [hg x hx, Function.comp_apply, hlp] using!
        (h.reg_iff hs (u := u ∘ l)).symm
  · exact bright_transport e p l hp hq
      (fun _ hx _ => h.harm_iff (mem_interior_iff_mem_nhds.mp hx))
      (fun _ hx _ => h.reg_iff (mem_interior_iff_mem_nhds.mp hx)) hinge hy'

end OAI.AlgebraicGeometry.Langlands.Berk
