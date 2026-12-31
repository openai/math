module

public import OAI.MathematicalPhysics.VacuumCollapse.SmoothBranching.ADS.WallBoundaryMaps
import OAI.MathematicalPhysics.VacuumCollapse.SmoothBranching.Lor.LorGlobalAPI
import OAI.MathematicalPhysics.VacuumCollapse.SmoothBranching.LorConeFrame
import Mathlib.Analysis.Calculus.ContDiff.RCLike

/-!
# Spanning disks

* Sections, spans and slices: transversality, transfer and rigidity
* Whole developments: reversal and transfer
* A simple Cauchy criterion (compact time strips)
* Local clocks and straightening (also at the edge)

These are background geometric tools for assembling marked developments,
especially as in ADf3 (data coordinates), ADm (gluing) and ABV §15.
No PDE or global hypotheses are needed for the local geometry here.
The data are defined on the *interior* of the disk, so data equality
transports by ordinary interior local isometry calculus. Likewise rigidity
from matching a spacelike disk follows by the interior result and density.
At boundary points we also give convenient charts threaded by a timelike
direction, with time coordinate temporal at the point, respecting disk
coordinates even through the edge when straightening a spanning section.
A clock (local temporal function vanishing on the section) has a unique
sign germ in the region, even when only required to vanish on the disk.

Contract assumptions in some proofs: `SurfaceAPI` (data),
`Lor.GeoAPI` (rigidity), `Lor.PathCalc`, `Lor.PathTheory`,
`Lor.LimitAPI` (causal paths), `CurvatureAPI` (transport of Einstein).
-/

namespace OAI.MathematicalPhysics.VacuumCollapse.SmoothBranching.ADS

set_option autoImplicit false

@[expose] public section

noncomputable section

open SmoothBranching.Extensions

open _root_.Set _root_.Filter
open scoped _root_.ContDiff _root_.Matrix Topology Matrix.Norms.Elementwise

attribute [local irreducible] CdWithinAt HasJacWithinAt

variable {k l : ℕ∞ω} {M N : Mfd 4} {W : Wall M} {X : Wall N}
    {U : Set M} {T : Set N} {B B' : Set (V 3)} {σ σ' : V 3 → M} {τ : V 3 → N}
    {z : V 3} {f : M → N} {b : cyl → cyl} {r : cyl → ℝ}

namespace Wall

/-! ## Transversality -/

lemma Dirichlet.section_transverse (h : W.Dirichlet k U) (hz : σ z ∈ W.face U)
    (hc : CdAt (flat 3) M 1 σ z) (hp : (W.h.first (flat 3) σ z).PosDef) :
    jac (flat 3) line (W.Ω ∘ σ) z ≠ 0 := by
  obtain ⟨v, ht, hv⟩ := h.exists_time hz
  have hd : (prependCol v (jac (flat 3) M σ z)).det ≠ 0 :=
    (h.good hz.1).prepend_det_ne hp ht
  rw [jac_comp (M := flat 3) z ((h.cdNear.cdAt hz.1).of_le h.one_le) hc]
  intro he
  refine h.transverse _ hz (mat_ext_mulVec fun w => ?_)
  obtain ⟨a, u, rfl⟩ := prependCol_surjective hd w
  rw [Matrix.mulVec_add, Matrix.mulVec_smul, hv, smul_zero, Matrix.mulVec_mulVec, he,
    zero_add, Matrix.zero_mulVec, Matrix.zero_mulVec]

lemma Dirichlet.section_interior (h : W.Dirichlet k U) (hm : ∀ᶠ y in 𝓝 z, σ y ∈ U)
    (hc : CdAt (flat 3) M 1 σ z) (hp : (W.h.first (flat 3) σ z).PosDef) :
    σ z ∈ interior U := by
  rcases h.dichotomy hm.self_of_nhds with hs | hs
  · exact hs
  · have he := map_nhds_of_jac_ne_zero
      (((h.cdNear.cdAt hs.1).of_le h.one_le).comp (M := flat 3) z hc)
        (h.section_transverse hs hc hp)
    have hi : Ici 0 ∈ 𝓝 (W.Ω (σ z)) :=
      he ▸ (show Ici 0 ∈ map (W.Ω ∘ σ) (𝓝 z) from hm.mono fun _ hy => h.nonneg hy)
    rw [← mem_interior_iff_mem_nhds, interior_Ici, hs.2] at hi
    exact (lt_irrefl (0 : ℝ) hi).elim

lemma spacelike_phys (hp : (W.h.first (flat 3) σ z).PosDef) :
    (W.g.first (flat 3) σ z).PosDef := by
  let a := if 0 < W.Ω (σ z) then (W.Ω (σ z)^2)⁻¹ else (1 : ℝ)
  change Matrix.PosDef (pull (a • W.h.mat (σ z)) (jac (flat 3) M σ z))
  rw [smul_pull]
  apply hp.smul
  unfold a
  split
  · positivity
  · exact zero_lt_one

namespace Section

lemma of_le (s : W.Section k B σ) (hl : 2 ≤ l) (hle : l ≤ k) :
    W.Section l B σ :=
  ⟨s.compact, s.around.of_le hl hle, s.cd.of_le hle, s.spacelike, s.injOn⟩

lemma mono (s : W.Section k B σ) (hc : IsCompact B') (hs : B' ⊆ B) :
    W.Section k B' σ :=
  ⟨hc, s.around.mono (image_mono hs), s.cd.mono hs, fun _ hz => s.spacelike _ (hs hz),
    s.injOn.mono hs⟩

lemma isCompact_image (s : W.Section k B σ) : IsCompact (σ '' B) :=
  s.compact.image_of_continuousOn s.cd.continuousOn

lemma cdAt_one (s : W.Section k B σ) (hz : z ∈ B) : CdAt (flat 3) M 1 σ z :=
  (s.cd.cdAt hz).of_le (le_trans (by decide) s.around.low)

lemma nonneg (s : W.Section k B σ) (hz : z ∈ B) : 0 ≤ W.Ω (σ z) :=
  s.around.nonneg (mem_image_of_mem σ hz)

lemma transverse (s : W.Section k B σ) (hz : z ∈ B) (he : W.Ω (σ z) = 0) :
    jac (flat 3) line (W.Ω ∘ σ) z ≠ 0 :=
  s.around.region.section_transverse ⟨s.around.subset_region ⟨z, hz, rfl⟩, he⟩
    (s.cdAt_one hz) (s.spacelike _ hz)

lemma maps_interior (s : W.Section k B σ) (h : W.Dirichlet l U) (hm : MapsTo σ B U) :
    MapsTo σ (interior B) (interior U) :=
  fun _ hz => h.section_interior
    (Eventually.mono (eventually_mem_set.mpr (mem_interior_iff_mem_nhds.mp hz)) fun _ hh => hm hh)
    (s.cdAt_one (interior_subset hz)) (s.spacelike _ (interior_subset hz))

lemma pos (s : W.Section k B σ) (hz : z ∈ interior B) : 0 < W.Ω (σ z) := by
  obtain ⟨_, h, hm⟩ := s.around
  exact h.pos (s.maps_interior h.toDirichlet (mapsTo_iff_image_subset.mpr hm) hz)

lemma phys (s : W.Section k B σ) (hz : z ∈ B) : (W.g.first (flat 3) σ z).PosDef :=
  spacelike_phys (s.spacelike _ hz)

lemma reverse (s : W.Section k B σ) : W.reverse.Section k B σ :=
  ⟨s.compact, s.around.reverse, s.cd, s.spacelike, s.injOn⟩

lemma remark (s : W.Section k B σ) (hb : IsWarp b r) : (W.remark b).Section k B σ :=
  ⟨s.compact, s.around.remark hb, s.cd, s.spacelike, s.injOn⟩

lemma precomp (s : W.Section k B σ) {a : V 3 → V 3} (hc : IsCompact B')
    (hm : MapsTo a B' B) (hi : InjOn a B') (ha : CdNear (flat 3) (flat 3) k a B')
    (hd : ∀ z ∈ B', (jac (flat 3) (flat 3) a z).det ≠ 0) :
    W.Section k B' (σ ∘ a) := by
  refine ⟨hc, s.around.mono ?_, s.cd.comp ha hm, fun z hz => ?_, s.injOn.comp hi hm⟩
  · rw [image_comp]
    exact image_mono hm.image_subset
  · have hk : 1 ≤ k := le_trans (by decide) s.around.low
    rw [first_precomp W.h (s.cdAt_one (hm hz)) ((ha.cdAt hz).of_le hk)]
    exact (s.spacelike _ (hm hz)).pull_of_det_ne (hd _ hz)

lemma copy (s : W.Section k B σ) (c : W.Copy X k (σ '' B) f) :
    X.Section k B (f ∘ σ) := by
  refine ⟨s.compact, by rw [image_comp]; exact c.image,
    (c.cdNear.of_le le_self_add).comp s.cd (mapsTo_image ..), fun z hz => ?_,
    c.injOn.comp s.injOn (mapsTo_image ..)⟩
  obtain ⟨_, _, h, h', hm, i⟩ := c
  obtain ⟨a, hp, he⟩ := i.first h.toBasic h'.toBasic (hm ⟨_, hz, rfl⟩) (s.cdAt_one hz)
  rw [he]
  exact (s.spacelike _ hz).smul hp

lemma localize (s : W.Section k B σ) (hz : z ∈ B) {P : V 3 → Prop}
    (h : ∀ᶠ w in 𝓝[B] z, P w) :
    ∀ᶠ y in 𝓝 (σ z), ∀ w ∈ B, σ w = y → P w := by
  obtain ⟨O, ho, hzO, hs⟩ := mem_nhdsWithin.mp h
  have hc := ((s.compact.diff ho).image_of_continuousOn
    (s.cd.continuousOn.mono sdiff_subset)).isClosed
  have hn : σ z ∈ (σ '' (B \ O))ᶜ :=
    fun ⟨_, ⟨hw, hwn⟩, he⟩ => hwn ((s.injOn hw hz he).symm ▸ hzO)
  filter_upwards [hc.isOpen_compl.eventually_mem hn] with y hy w hw rfl
  exact hs ⟨by_contra fun hh => hy ⟨w, ⟨hw, hh⟩, rfl⟩, hw⟩

end Section

lemma Emb.asCopy (i : W.Emb X k U T f) (h : W.Local k U) (h' : X.Local k T) {K : Set M}
    (hs : K ⊆ U) : W.Copy X k K f :=
  ⟨_, _, h, h', hs, i⟩

/-! ## Spans and slices -/

lemma Section.congr (s : W.Section k B σ) (hu : UniqueDiffOn ℝ B)
    (hc : CdNear (flat 3) M k σ' B) (he : EqOn σ' σ B) : W.Section k B σ' := by
  refine ⟨s.compact, he.image_eq.symm ▸ s.around, hc, fun z hz => ?_,
    he.injOn_iff.mpr s.injOn⟩
  have hk : 1 ≤ k := le_trans (by decide) s.around.low
  have hσ := (s.cdAt_one hz).hasJacAt le_rfl
  have he' : jac (flat 3) M σ' z = jac (flat 3) M σ z :=
    ((hc.cdAt hz).hasJacAt hk).hasJacWithinAt.unique
      (uniqueJacWithinAt_flat_iff.mpr (hu z hz))
      (hσ.hasJacWithinAt.congr_of_eventuallyEq_of_mem he.eventuallyEq_nhdsWithin hz)
  rw [Lor.first, Mfd.pullback, he hz, he']
  exact s.spacelike _ hz

lemma ToFace.copy_face (h : W.ToFace σ) (c : W.Copy X k (σ '' disk) f) (p : sph 2) :
    f (σ p.1) ∈ X.face (f '' (σ '' disk)) := by
  rw [c.face_image]
  exact ⟨_, ⟨mem_image_of_mem σ (sphere_mem_disk p), h p⟩, rfl⟩

lemma ToFace.copy (h : W.ToFace σ) (c : W.Copy X k (σ '' disk) f) :
    X.ToFace (f ∘ σ) := fun p => (h.copy_face c p).2

lemma ToFace.copy_rim (h : W.ToFace σ) (c : W.Copy X k (σ '' disk) f) :
    X.rim (f ∘ σ) = W.rim σ :=
  funext fun p => c.mark ⟨mem_image_of_mem σ (sphere_mem_disk p), h p⟩

lemma rim_congr (he : EqOn σ' σ disk) : W.rim σ' = W.rim σ :=
  funext fun p => congrArg W.mark (he (sphere_mem_disk p))

namespace Span

lemma copy (s : W.Span σ) (c : W.Copy X ∞ (σ '' disk) f) : X.Span (f ∘ σ) :=
  ⟨s.toSection.copy c, s.toFace.copy c⟩

lemma reverse (s : W.Span σ) : W.reverse.Span σ := ⟨s.toSection.reverse, s.toFace⟩

lemma remark (s : W.Span σ) (hb : IsWarp b r) : (W.remark b).Span σ :=
  ⟨s.toSection.remark hb, s.toFace⟩

lemma boundary (s : W.Span σ) (hm : MapsTo σ disk U) (p : sph 2) :
    σ p.1 ∈ W.face U := ⟨hm (sphere_mem_disk p), s.toFace p⟩

lemma congr (s : W.Span σ) (hc : CdNear (flat 3) M ∞ σ' disk) (he : EqOn σ' σ disk) :
    W.Span σ' :=
  ⟨s.toSection.congr uniqueDiffOn_disk hc he, fun p => by
    rw [he (sphere_mem_disk p)]; exact s.toFace p⟩

lemma face (s : W.Span σ) :
    W.face (σ '' disk) = range fun p : sph 2 => σ p.1 := by
  refine Subset.antisymm ?_ (range_subset_iff.mpr (s.boundary (mapsTo_image ..)))
  rintro _ ⟨⟨z, hz, rfl⟩, he⟩
  rcases disk_cases hz with hz | ⟨p, rfl⟩
  · exact ((s.pos hz).ne' he).elim
  · exact ⟨p, rfl⟩

lemma dom (s : W.Span σ) : W.dom (σ '' disk) = range (W.rim σ) := by
  rw [Wall.dom, s.face, ← range_comp]
  rfl

lemma slice (s : W.Span σ) (hm : MapsTo σ disk U) (he : ∀ p, W.rim σ p = (0, p)) :
    W.Slice U σ :=
  ⟨s.cd, s.spacelike, hm, s.boundary hm, he, s.injOn⟩

end Span

namespace Slice

lemma toFace (s : W.Slice U σ) : W.ToFace σ := fun p => (s.boundary p).2

lemma span (s : W.Slice U σ) (h : W.Local ∞ U) : W.Span σ :=
  ⟨⟨isCompact_disk, h.around.mono s.maps.image_subset, s.cdNear, s.spacelike, s.injOn⟩,
    s.toFace⟩

lemma rim (s : W.Slice U σ) (p : sph 2) : W.rim σ p = (0, p) := s.mark p

lemma rim_eq (s : W.Slice U σ) (s' : X.Slice T τ) : W.rim σ = X.rim τ :=
  funext fun p => (s.rim p).trans (s'.rim p).symm

lemma of_maps {U' : Set M} (s : W.Slice U σ) (hm : MapsTo σ disk U') : W.Slice U' σ :=
  ⟨s.cdNear, s.spacelike, hm, fun p => ⟨hm (sphere_mem_disk p), s.toFace p⟩, s.mark, s.injOn⟩

lemma reverse (s : W.Slice U σ) : W.reverse.Slice U σ := by
  refine ⟨s.cdNear, s.spacelike, s.maps, s.boundary, fun p => ?_, s.injOn⟩
  change cylRev _ = _
  rw [s.mark]
  simp [cylRev]

lemma image (s : W.Slice U σ) (h : W.Local ∞ U) (h' : X.Local ∞ T)
    (i : W.Emb X ∞ U T f) : X.Slice T (f ∘ σ) := by
  have c := i.asCopy h h' s.maps.image_subset
  apply ((s.span h).copy c).slice ((i.maps h.toBasic).comp s.maps)
  rw [s.toFace.copy_rim c]
  exact s.mark

end Slice

/-! ## Data transfer and rigidity -/

lemma data_h (hz : z ∈ interior disk) :
    (W.data σ).h z = W.g.first (flat 3) σ z := indicator_of_mem hz _

lemma data_k (hz : z ∈ interior disk) :
    (W.data σ).k z = W.g.dataK (flat 3) σ z := indicator_of_mem hz _

lemma data_eq_iff : W.data σ = X.data τ ↔ ∀ z ∈ interior disk,
    W.g.first (flat 3) σ z = X.g.first (flat 3) τ z ∧
    W.g.dataK (flat 3) σ z = X.g.dataK (flat 3) τ z := by
  constructor
  · intro he z hz
    rw [← data_h hz, ← data_h hz, ← data_k hz, ← data_k hz, he]
    exact ⟨rfl, rfl⟩
  · intro h
    exact IData.ext (indicator_congr (fun _ hz => (h _ hz).1))
      (indicator_congr (fun _ hz => (h _ hz).2))

lemma remark_data (W : Wall M) (b : cyl → cyl) : (W.remark b).data = W.data := rfl

section
variable [SurfaceAPI]

lemma data_congr (he : EqOn σ' σ disk) : W.data σ' = W.data σ := by
  apply data_eq_iff.mpr
  intro z hz
  have hs : σ' =ᶠ[𝓝 z] σ := by
    filter_upwards [mem_interior_iff_mem_nhds.mp hz] with _ h using he h
  exact ⟨Lor.first_congr .rfl hs, Lor.dataK_congr .rfl hs⟩

lemma Section.reverse_data (s : W.Section k disk σ) :
    W.reverse.data σ = ⟨(W.data σ).h, fun z => - (W.data σ).k z⟩ := by
  obtain ⟨U, h, hm⟩ := s.around
  unfold data
  rw [reverse_g, show W.g.reverse.first = W.g.first from rfl]
  apply IData.ext
  · rfl
  dsimp only
  rw [← indicator_neg]
  refine indicator_congr fun z hz => ?_
  exact Lor.reverse_dataK (h.phys.good _ (s.maps_interior h.toDirichlet
    (mapsTo_iff_image_subset.mpr hm) hz)) (s.phys (interior_subset hz))

lemma Section.imm_data (s : W.Section k disk σ)
    (h : W.Dirichlet l U) (h' : X.Basic l T) (i : W.Imm X l U T f) (hm : MapsTo σ disk U) :
    X.data (f ∘ σ) = W.data σ := by
  apply data_eq_iff.mpr
  intro z hz
  have hx := s.maps_interior h hm hz
  have he := interior_subset hz
  exact ⟨i.phys.first_comp (s.cdAt_one he) hx,
    (i.phys.of_le h.one_le).dataK_comp (h'.phys.of_le h.one_le)
      ((s.cd.cdAt he).of_le s.around.low) hx (s.phys he)⟩

lemma Section.copy_data (s : W.Section k disk σ) (c : W.Copy X l (σ '' disk) f) :
    X.data (f ∘ σ) = W.data σ := by
  obtain ⟨_, _, h, h', hs, i⟩ := c
  exact s.imm_data h.toDirichlet h'.toBasic i.toImm (mapsTo_iff_image_subset.mpr hs)

variable [Lor.GeoAPI] {f' : M → N}

lemma Imm.eqOn_of_section (i : W.Imm X l U T f) (i' : W.Imm X l U T f')
    (h : W.Basic l U) (h' : X.Basic l T) (hc : IsPreconnected U)
    (s : W.Section k B σ) (hz : z ∈ interior B) (hx : σ z ∈ U)
    (he : f ∘ σ =ᶠ[𝓝 z] f' ∘ σ) : EqOn f f' U := by
  have hx' := h.interior_iff.mpr ⟨hx, s.pos hz⟩
  refine i.eqOn i' h h' hc hx' he.eq_of_nhds ?_
  exact i.phys.jac_eq_of_slice i'.phys (M := flat 3) (f := σ) (x := z)
    (h'.phys.good _ (i.phys.mapsTo hx'))
    (s.cdAt_one (interior_subset hz)) hx' hx' (s.phys (interior_subset hz)) he

lemma Imm.eqOn_of_span (i : W.Imm X l U T f) (i' : W.Imm X l U T f')
    (h : W.Basic l U) (h' : X.Basic l T) (hc : IsPreconnected U)
    (s : W.Span σ) (hm : MapsTo σ disk U)
    (he : EqOn (f ∘ σ) (f' ∘ σ) disk) : EqOn f f' U := by
  have hz := zero_mem_interior_disk
  apply i.eqOn_of_section i' h h' hc s.toSection hz (hm (interior_subset hz))
  filter_upwards [mem_interior_iff_mem_nhds.mp hz] with _ h using he h

end

/-! ## Whole developments -/

lemma Imm.map_causalOn [Lor.PathCalc] (i : W.Imm X k U T f)
    (h : W.Basic k U) (h' : X.Basic k T)
    {p : ℝ → M} {I : Set ℝ} (hp : W.h.CausalOn p I) (hm : MapsTo p I U) :
    X.h.CausalOn (f ∘ p) I :=
  hp.map (fun _ ht => i.cdAt_one (hm ht)) fun _ ht _ => (i.causal_iff h h' (hm ht)).mpr

lemma Emb.cauchy [Lor.PathCalc] [Nonempty M] (i : W.Emb X k U T f)
    (h : W.Basic k U) (h' : X.Basic k T)
    {S : Set M} (hs : W.h.Cauchy U S) :
    X.h.Cauchy (f '' U) (f '' S) := by
  obtain ⟨g, j, hl⟩ := i.exists_inverse h h'
  have hin := h'.mono (i.relOpen_image h h')
  refine ⟨image_mono hs.subset, ?_, fun p hp => ?_⟩
  · rintro _ ⟨a, ha, rfl⟩ _ ⟨b, hb, rfl⟩ _ hc hd
    have ha' := hs.subset ha
    have hb' := hs.subset hb
    exact j.injOn ⟨_, ha', rfl⟩ hc.right_mem (hs.acausal ((hl ha').symm ▸ ha)
      ((hl hb').symm ▸ hb) (j.map_causal hin h hc) (j.map_causal hin h hd))
  · have he (t : ℝ) : f (g (p t)) = p t := by
      obtain ⟨_, hx, ex⟩ := hp.mem t
      rw [← ex, hl hx]
    have ht {l : Filter ℝ} {x} (hx : x ∈ U) (hl : Tendsto (g ∘ p) l (𝓝 x)) :
        Tendsto p l (𝓝 (f x)) :=
      ((i.cdAt_one hx).continuousAt.tendsto.comp hl).congr he
    have hp' : W.h.Line U (g ∘ p) :=
      ⟨j.map_causalOn hin h hp.causalOn (fun _ _ => hp.mem _),
        fun t => j.maps hin (hp.mem t),
        fun x hx hl => hp.future _ ⟨x, hx, rfl⟩ (ht hx hl),
        fun x hx hl => hp.past _ ⟨x, hx, rfl⟩ (ht hx hl)⟩
    obtain ⟨t, ht⟩ := hs.meets hp'
    exact ⟨t, _, ht, he t⟩

namespace Whole

lemma maps_interior (h : W.Whole U σ) : MapsTo σ (interior disk) (interior U) :=
  h.span.maps_interior h.toDirichlet h.maps

lemma boundary (h : W.Whole U σ) (p : sph 2) : σ p.1 ∈ W.face U :=
  h.span.boundary h.maps p

lemma nonempty (h : W.Whole U σ) : U.Nonempty :=
  ⟨_, h.maps (interior_subset zero_mem_interior_disk)⟩

lemma congr (h : W.Whole U σ) (hc : CdNear (flat 3) M ∞ σ' disk)
    (he : EqOn σ' σ disk) : W.Whole U σ' :=
  ⟨h.toLocal, h.span.congr hc he, by rw [he.image_eq]; exact h.cauchy⟩

lemma reverse [Lor.PathTheory] [Lor.LimitAPI] (h : W.Whole U σ) :
    W.reverse.Whole U σ :=
  ⟨h.toLocal.reverse, h.span.reverse, h.cauchy.reverse⟩

lemma remark (h : W.Whole U σ) (hb : IsWarp b r) : (W.remark b).Whole U σ :=
  ⟨h.toLocal.remark hb, h.span.remark hb, h.cauchy⟩

lemma image [Lor.PathCalc] (h : W.Whole U σ) (h' : X.Local ∞ T) (i : W.Emb X ∞ U T f) :
    X.Whole (f '' U) (f ∘ σ) := by
  have : Nonempty M := ⟨σ 0⟩
  refine ⟨h'.mono (i.relOpen_image h.toBasic h'.toBasic),
    h.span.copy (i.asCopy h.toLocal h' h.cauchy.subset), ?_⟩
  rw [image_comp]
  exact i.cauchy h.toBasic h'.toBasic h.cauchy

end Whole

lemma Dev.whole (h : W.Dev U σ) : W.Whole U σ :=
  ⟨h.toLocal, h.slice.span h.toLocal, h.cauchy⟩

lemma Dev.reverse [Lor.PathTheory] [Lor.LimitAPI] (h : W.Dev U σ) :
    W.reverse.Dev U σ :=
  ⟨h.toGood.reverse, h.slice.reverse, h.cauchy.reverse⟩

/-! ## Clock transfer -/

section
variable [Lor.PathCalc] {K : Set M} {x : M} {t : M → ℝ}

lemma Copy.pull_temporalAt (c : W.Copy X k K f) (hx : x ∈ K)
    {u : N → ℝ} (hu : X.h.TemporalAt u (f x)) : W.h.TemporalAt (u ∘ f) x := by
  obtain ⟨_, _, h, h', hs, i⟩ := c
  exact i.temporalAt h.toBasic h'.toBasic (hs hx) hu

lemma Copy.push_temporalAt (c : W.Copy X k K f) (hx : x ∈ K) (ht : W.h.TemporalAt t x) :
    ∃ u, X.h.TemporalAt u (f x) ∧ u ∘ f =ᶠ[𝓝 x] t := by
  have : Nonempty M := ⟨x⟩
  obtain ⟨e, rfl, hs, -, -, c'⟩ := c.exists_oph
  refine ⟨t ∘ e.symm, c'.pull_temporalAt (mem_image_of_mem e hx) ?_, ?_⟩
  · rwa [e.left_inv (hs hx)]
  · filter_upwards [e.open_source.eventually_mem (hs hx)] with y hy
    exact congrArg t (e.left_inv hy)

lemma Clock.copy (h : W.Clock σ z t) (hc : ContinuousAt σ z)
    (c : W.Copy X k K f) (hz : σ z ∈ K) :
    ∃ u, X.Clock (f ∘ σ) z u ∧ u ∘ f =ᶠ[𝓝 (σ z)] t := by
  obtain ⟨u, hu, he⟩ := c.push_temporalAt hz h.1
  refine ⟨u, ⟨hu, ?_⟩, he⟩
  filter_upwards [hc.eventually he, h.2] with _ ha hb using ha.trans hb

lemma Clock.reverse (h : W.Clock σ z t) : W.reverse.Clock σ z (-t) :=
  ⟨h.1.reverse, h.2.mono fun _ he => neg_eq_zero.mpr he⟩

end

end Wall

/-! ## A Cauchy criterion -/

section
variable [Lor.PathTheory] [Lor.LimitAPI]

lemma cauchy_temporal {g : Lor M} {t : M → ℝ} {a : ℝ}
    (h : g.GoodOn U) (ht : g.TemporalOn t U)
    (hc : ∀ x ∈ U, IsCompact (U ∩ t ⁻¹' uIcc a (t x))) :
    g.Cauchy U {x ∈ U | t x = a} := by
  refine ⟨fun _ hx => hx.1, ?_, fun p hp => ?_⟩
  · intro x hx y hy _ h₁ h₂
    by_contra he
    exact (h₁.temporal_lt h ht he).not_ge
      ((h₂.temporal_le ht).trans_eq (hy.2.trans hx.2.symm))
  · have hk := hc _ (hp.mem 0)
    have hs := ht.stronglyCausal h
    obtain ⟨r, hr, hpr⟩ := ((eventually_ge_atTop 0).and
      (hp.reverse.ray.escapes hs.reverse hk inter_subset_left)).exists
    obtain ⟨s, hs, hps⟩ := ((eventually_ge_atTop 0).and
      (hp.ray.escapes hs hk inter_subset_left)).exists
    have hcont : Continuous (t ∘ p) := continuous_iff_continuousAt.mpr fun _ =>
      (ht _ (hp.mem _)).cdAt.continuousAt.comp hp.continuous.continuousAt
    have ha : a ∈ Icc (t (p (-r))) (t (p s)) :=
      ⟨le_of_not_ge fun hr' => hpr ⟨hp.mem _, mem_uIcc_of_le hr'
        ((hp.causal (neg_nonpos.mpr hr)).temporal_le ht)⟩,
        le_of_not_ge fun hs' => hps ⟨hp.mem _, mem_uIcc.mpr
          (.inr ⟨(hp.causal hs).temporal_le ht, hs'⟩)⟩⟩
    obtain ⟨u, -, hu⟩ := isPreconnected_univ.intermediate_value (mem_univ (-r)) (mem_univ s)
      hcont.continuousOn ha
    exact ⟨u, hp.mem _, hu⟩

lemma cauchy_slab {g : Lor (flat 4)} {I : Set ℝ} (hI : I.OrdConnected) (h0 : 0 ∈ I)
    (h : g.GoodOn (tube ∩ {p | p 0 ∈ I}))
    (ht : g.TemporalOn (fun p : V 4 => p 0) (tube ∩ {p | p 0 ∈ I})) :
    g.Cauchy (tube ∩ {p | p 0 ∈ I}) sheet := by
  have he : sheet = {p ∈ tube ∩ {p | p 0 ∈ I} | p 0 = 0} := by
    ext p
    refine ⟨?_, fun ⟨⟨hp, _⟩, e⟩ => ⟨_, hp, (congrArg (fun t => tx t (sp p)) e.symm).trans
      (tx_sp p)⟩⟩
    rintro ⟨_, hz, rfl⟩
    exact ⟨⟨tx_mem_tube.mpr hz, h0⟩, rfl⟩
  rw [he]
  apply cauchy_temporal h ht
  intro p hp
  have hs := hI.uIcc_subset h0 hp.2
  have hc := ((isCompact_uIcc (a := 0) (b := p 0)).prod isCompact_disk).image
    (continuous_fst.tx continuous_snd)
  convert hc using 1
  ext q
  refine ⟨fun ⟨⟨hq, _⟩, h0⟩ => ⟨(q 0, sp q), ⟨h0, hq⟩, tx_sp q⟩, ?_⟩
  rintro ⟨⟨t, z⟩, ⟨ht, hz⟩, rfl⟩
  exact ⟨⟨tx_mem_tube.mpr hz, hs ht⟩, ht⟩

end

/-! ## Local straightening -/

section

/-- Chart adapted at a point of a spacelike surface. -/
structure SurfaceChart (g : Lor M) (k : ℕ∞ω) (σ : V 3 → M) (a : ℝ) (z : V 3)
    (e : OpenPartialHomeomorph M (V 4)) : Prop where
  chart : IsChart M k e
  mem : tx a z ∈ e.target
  eq : e.symm ∘ tx a =ᶠ[𝓝 z] σ
  time : g.time (σ z) (jac (flat 4) M e.symm (tx a z) *ᵥ tx 1 0)
  temporal : g.TemporalAt (fun x => e x 0) (σ z)

variable {g : Lor M} {a : ℝ} {e : OpenPartialHomeomorph M (V 4)}

lemma SurfaceChart.center (s : SurfaceChart g k σ a z e) :
    e.symm (tx a z) = σ z := s.eq.eq_of_nhds

lemma SurfaceChart.source (s : SurfaceChart g k σ a z e) : σ z ∈ e.source :=
  s.center ▸ (e.map_target s.mem)

lemma SurfaceChart.comp (s : SurfaceChart g k σ a z e) :
    e ∘ σ =ᶠ[𝓝 z] tx a := by
  filter_upwards [s.eq, (cd_tx (k := 0) a z).continuousAt.eventually
    (e.open_target.eventually_mem s.mem)] with _ he hy
  rw [Function.comp_apply, ← he]
  exact e.right_inv hy

lemma cd_eval {n : ℕ} (i : Fin n) : Cd (flat n) line k (fun p => p i) :=
  (cd_iff_contDiff (flat n) line).mpr (contDiff_apply ..)

lemma jac_eval {n : ℕ} (i : Fin n) (x v : V n) :
    (jac (flat n) line (fun p => p i) x *ᵥ v) 0 = v i := by
  let L : V n →L[ℝ] ℝ := ContinuousLinearMap.proj i
  change (jac (flat n) line L x *ᵥ v) 0 = v i
  rw [jac_mulVec, L.fderiv]
  rfl

private lemma surfaceChart_aux (hk : 1 ≤ k) (hg : (g.cone (σ z)).Good)
    (hp : (g.first (flat 3) σ z).PosDef) {F : V 4 → M}
    (hc : ∀ᶠ p in 𝓝 (tx a z), CdAt (flat 4) M k F p)
    (he : F ∘ tx a =ᶠ[𝓝 z] σ)
    (ht : g.time (σ z) (jac (flat 4) M F (tx a z) *ᵥ tx 1 0)) :
    ∃ e, SurfaceChart g k σ a z e ∧ ⇑e.symm = F := by
  let J := jac (flat 4) M F (tx a z)
  let u := J *ᵥ tx 1 0
  have hj : J = prependCol u (jac (flat 3) M σ z) := by
    unfold u J
    rw [← jac_congr (M := flat 3) he, jac_comp (M := flat 3) z (hc.self_of_nhds.of_le hk)
      (cd_tx a z), jac_tx, tx_single_zero, Matrix.mulVec_single_one]
    exact (prependCol_mul_sliceIncl_self _).symm
  change (pull (g.cone (σ z)).g (jac (flat 3) M σ z)).PosDef at hp
  have ht' : (g.cone (σ z)).time u := ht
  have hd : J.det ≠ 0 := hj.symm ▸ hg.prepend_det_ne hp ht'
  have hc' : CdNear (flat 4) M k F {tx a z} := cdNear_iff.mpr (by simpa using hc)
  obtain ⟨E, eF, hE, ch, ch'⟩ := hc'.exists_oph hk (by simpa [J] using hd)
    (injOn_singleton ..) (by simp [nhdsWithin_singleton])
  let e := E.symm
  have hx : tx a z ∈ e.target := hE rfl
  have hx' : σ z ∈ e.source := by rw [← he.eq_of_nhds, ← eF]; exact e.map_target hx
  have hz : e (σ z) = tx a z := by rw [← he.eq_of_nhds, ← eF]; exact e.right_inv hx
  have hh : IsChart M k e := ⟨ch', ch⟩
  have ej : ⇑e.symm = F := eF
  refine ⟨e, ⟨hh, hx, by rwa [ej], by rwa [ej], ?_⟩, ej⟩
  have h₁ := hh.of_le hk
  refine ⟨(cd_eval 0).cdAt.comp _ (h₁.cdAt hx'), fun v hv hv0 => ?_⟩
  change 0 < (jac M line ((fun p : V 4 => p 0) ∘ e) _ *ᵥ _) 0
  rw [jac_comp (σ z) (cd_eval 0).cdAt (h₁.cdAt hx'), ← Matrix.mulVec_mulVec, jac_eval]
  apply (hg.sliced_prepend hp ht').causal_pos
  · rw [← hg.pull_prepend hp ht', ← hj, Cone.pull_causal _ hd,
      Matrix.mulVec_mulVec, show J * _ = 1 by
        simpa [hz, ej] using h₁.jac_left_inv hx', Matrix.one_mulVec]
    exact hv
  · exact mulVec_ne_zero (mulVec_injective_iff_det_ne.mpr (h₁.det_jac_ne hx')) hv0

private lemma jac_shoot (p : V 4) (r : V 3 → V 4) (a : ℝ) (u : V 4)
    (h : CdAt (flat 3) (flat 4) 1 r (sp p)) :
    jac (flat 4) (flat 4) (fun q => r (sp q) + (q 0 - a) • u) p *ᵥ tx 1 0 = u := by
  rw [jac_mulVec]
  let L : V 4 →L[ℝ] ℝ := ContinuousLinearMap.proj 0
  let R := fderiv ℝ r (sp p)
  have hd : HasFDerivAt (fun q : V 4 => r (sp q) + (q 0 - a) • u)
      (R.comp (spCLM 3) + L.smulRight u) p := by
    have hd : HasFDerivAt r R (sp p) :=
      ((cdAt_flat_iff.mp h).differentiableAt (by decide)).hasFDerivAt
    exact (hd.comp p (spCLM 3).hasFDerivAt).add
      ((L.hasFDerivAt.sub_const a).smul_const u)
  rw [hd.fderiv]
  change R (sp (tx 1 0)) + (tx 1 (0 : V 3) 0) • u = u
  rw [sp_tx, tx_zero, map_zero, one_smul, zero_add]

private lemma surfaceChart_shoot (hk : 1 ≤ k) (hg : (g.cone (σ z)).Good)
    (hc : ∀ᶠ y in 𝓝 z, CdAt (flat 3) M k σ y)
    (hp : (g.first (flat 3) σ z).PosDef)
    (ch : IsChart M k e) (hm : σ z ∈ e.source)
    {v : V 4} (ht : g.time (σ z) v) (a : ℝ) :
    ∃ i, SurfaceChart g k σ a z i ∧
      ∀ᶠ p in 𝓝 (tx a z), e (i.symm p) =
        e (σ (sp p)) + (p 0 - a) • (jac M (flat 4) e (σ z) *ᵥ v) := by
  let u := jac M (flat 4) e (σ z) *ᵥ v
  let L (p : V 4) := e (σ (sp p)) + (p 0 - a) • u
  have hL (y : V 3) : L (tx a y) = e (σ y) := by simp [L]
  have hs := hc.self_of_nhds.continuousAt.eventually (e.open_source.eventually_mem hm)
  have hcL : ∀ᶠ p in 𝓝 (tx a z), CdAt (flat 4) (flat 4) k L p := by
    have hm : Tendsto sp (𝓝 (tx a z)) (𝓝 z) := by
      simpa only [sp_tx] using continuous_sp.tendsto (tx a z)
    have hn : Cd (flat 4) (flat 4) k (fun p => (p 0 - a) • u) :=
      cd_flat_iff.mpr (((contDiff_apply ..).sub contDiff_const).smul contDiff_const)
    filter_upwards [hm.eventually hc, hm.eventually hs] with _ hd hs
    exact ((ch.cdAt hs).comp _ (hd.comp _ cd_sp.cdAt)).add hn.cdAt
  have hmL := hcL.self_of_nhds.continuousAt.eventually
    (e.open_target.eventually_mem ((hL z).symm ▸ e.map_source hm))
  have hcF : ∀ᶠ p in 𝓝 (tx a z), CdAt (flat 4) M k (e.symm ∘ L) p := by
    filter_upwards [hmL, hcL] with _ hm hd using (ch.symm_cdAt hm).comp _ hd
  have he : (e.symm ∘ L) ∘ tx a =ᶠ[𝓝 z] σ := by
    filter_upwards [hs] with y hy
    rw [Function.comp_apply, Function.comp_apply, hL, e.left_inv hy]
  have hj : jac (flat 4) (flat 4) L (tx a z) *ᵥ tx 1 0 = u := by
    apply jac_shoot _ (e ∘ σ)
    rw [sp_tx]
    exact ((ch.cdAt hm).comp (M := flat 3) z hc.self_of_nhds).of_le hk
  have ht' : g.time (σ z) (jac (flat 4) M (e.symm ∘ L) (tx a z) *ᵥ tx 1 0) := by
    rw [jac_comp (M := flat 4) _ ((ch.of_le hk).symm_cdAt hmL.self_of_nhds)
      (hcL.self_of_nhds.of_le hk), ← Matrix.mulVec_mulVec, hj, hL]
    unfold u
    rwa [Matrix.mulVec_mulVec, (ch.of_le hk).jac_left_inv hm, Matrix.one_mulVec]
  obtain ⟨i, si, ei⟩ := surfaceChart_aux hk hg hp hcF he ht'
  refine ⟨i, si, ?_⟩
  rw [ei]
  filter_upwards [hmL] with _ hy using e.right_inv hy

lemma exists_surfaceChart (hk : 1 ≤ k) (hg : g.Regular k U) (hm : σ z ∈ U)
    (hc : ∀ᶠ y in 𝓝 z, CdAt (flat 3) M k σ y)
    (hp : (g.first (flat 3) σ z).PosDef) (a : ℝ) :
    ∃ e, SurfaceChart g k σ a z e := by
  obtain ⟨i, hi, -, -, ci, -⟩ := exists_chart_with_jac hg.isOpen hg.reg hm
    (A := 1) (by simp)
  obtain ⟨_, ht⟩ := (hg.good _ hm).exists_time
  obtain ⟨e, se, -⟩ := surfaceChart_shoot hk (hg.good _ hm) hc hp
    (ci.of_le le_self_add) hi ht a
  exact ⟨_, se⟩

lemma exists_local_clock (hk : 1 ≤ k) (hg : g.Regular k U) (hm : σ z ∈ U)
    (hc : ∀ᶠ y in 𝓝 z, CdAt (flat 3) M k σ y)
    (hp : (g.first (flat 3) σ z).PosDef) :
    ∃ t, CdNear M line k t {σ z} ∧ g.TemporalAt t (σ z) ∧ ∀ᶠ y in 𝓝 z, t (σ y) = 0 := by
  obtain ⟨e, se⟩ := exists_surfaceChart hk hg hm hc hp 0
  refine ⟨fun x => e x 0, ⟨_, e.open_source, singleton_subset_iff.mpr se.source, ?_⟩,
    se.temporal, ?_⟩
  · exact fun _ hx => ((cd_eval 0).cdAt.comp _ (se.chart.cdAt hx)).cdWithinAt
  · exact se.comp.mono fun _ he => congrFun he 0

lemma Wall.Section.exists_local_clock (s : W.Section k B σ) (hz : z ∈ B) :
    ∃ t, CdNear M line k t {σ z} ∧ W.Clock σ z t := by
  obtain ⟨_, h, hs⟩ := s.around
  obtain ⟨_, hu, hg⟩ := h.regularNear
  exact ADS.exists_local_clock h.one_le hg (hu (hs ⟨z, hz, rfl⟩)) (s.cd.eventually hz)
    (s.spacelike _ hz)

lemma Wall.Dirichlet.thread (h : W.Dirichlet k U) (hm : σ z ∈ U)
    (hc : ∀ᶠ y in 𝓝 z, CdAt (flat 3) M k σ y)
    (hp : (W.h.first (flat 3) σ z).PosDef) (a : ℝ) :
    ∃ e, SurfaceChart W.h k σ a z e ∧
      ∀ᶠ p in 𝓝 (tx a z), (0 ≤ W.Ω (e.symm p) ↔ 0 ≤ W.Ω (σ (sp p))) := by
  rcases h.dichotomy hm with hx | hx
  · obtain ⟨_, hu, hg⟩ := h.regularNear
    obtain ⟨e, se⟩ := exists_surfaceChart h.one_le hg (hu hm) hc hp a
    refine ⟨e, se, ?_⟩
    have hs : Tendsto sp (𝓝 (tx a z)) (𝓝 z) := by
      simpa only [sp_tx] using continuous_sp.tendsto (tx a z)
    filter_upwards [(e.continuousAt_symm se.mem).eventually
        (isOpen_interior.eventually_mem (se.center.symm ▸ hx)),
      (hc.self_of_nhds.continuousAt.tendsto.comp hs).eventually
        (isOpen_interior.eventually_mem hx)] with _ h₁ h₂
    exact iff_of_true (h.pos h₁).le (h.pos h₂).le
  · obtain ⟨i, hi, ci, ei, -⟩ := h.chart hx
    obtain ⟨v, ht, hv⟩ := h.exists_time hx
    obtain ⟨e, se, he⟩ := surfaceChart_shoot h.one_le (h.good hm) hc hp ci hi ht a
    refine ⟨_, se, ?_⟩
    rw [← show (fun p : V 4 => p 0) ∘ i = W.Ω from funext ei,
      jac_comp _ (cd_eval 0).cdAt ((ci.of_le h.one_le).cdAt hi),
      ← Matrix.mulVec_mulVec] at hv
    have hzero := congrFun hv 0
    rw [jac_eval, Pi.zero_apply] at hzero
    filter_upwards [he] with _ he
    rw [← ei, he, Pi.add_apply, Pi.smul_apply, hzero, smul_zero, add_zero, ei]

end

/-! ## Alignment with the disk -/

section

def diskZ : V 3 → ℝ := defZ ∘ tx 0

lemma diskZ_nonneg : 0 ≤ diskZ z ↔ z ∈ disk := defZ_nonneg.trans tx_mem_tube

lemma diskZ_pos : 0 < diskZ z ↔ z ∈ interior disk := by
  rw [diskZ, Function.comp_apply, defZ_pos, sp_tx]

lemma diskZ_zero : diskZ z = 0 ↔ z ⬝ᵥ z = 1 := by
  rw [diskZ, Function.comp_apply, defZ_zero, sp_tx, rad_eq_one]

lemma cd_diskZ : Cd (flat 3) line k diskZ := (cd_defZ k).comp (cd_tx 0)

lemma jac_diskZ_ne (he : diskZ z = 0) : jac (flat 3) line diskZ z ≠ 0 := by
  have hz := diskZ_nonneg.mp (le_of_eq he.symm)
  exact dirichlet_bg.section_transverse ⟨tx_mem_tube.mpr hz, he⟩ (cd_tx 0 z)
    (adapted_bg.spacelike z hz)

namespace Wall

lemma Section.align (s : W.Section k B σ) (hz : z ∈ disk) (hb : B ∈ 𝓝[disk] z)
    (hf : ∀ p : sph 2, p.1 ∈ B → W.Ω (σ p.1) = 0) :
    ∀ᶠ y in 𝓝 z, (0 ≤ W.Ω (σ y) ↔ y ∈ disk) := by
  have hx := mem_of_mem_nhdsWithin hz hb
  have hc : CdNear (flat 3) line 2 (W.Ω ∘ σ) B := by
    obtain ⟨_, h, hs⟩ := s.around
    exact (h.cdNear.comp s.cd (mapsTo_iff_image_subset.mpr hs)).of_le h.low
  rcases (diskZ_nonneg.mpr hz).eq_or_lt' with he | hp
  · have hz' : W.Ω (σ z) = 0 := hf ⟨_, diskZ_zero.mp he⟩ hx
    have hs := mem_nhdsWithin_iff_eventually.mp hb
    have hzero : ∀ᶠ y in 𝓝 z, diskZ y = 0 → (W.Ω ∘ σ) y = 0 := by
      filter_upwards [hs] with y hy hey
      exact hf ⟨_, diskZ_zero.mp hey⟩ (hy (diskZ_nonneg.mp (le_of_eq hey.symm)))
    have hpos : ∃ᶠ y in 𝓝 z, 0 < diskZ y ∧ 0 ≤ (W.Ω ∘ σ) y := by
      have : z ∈ closure (interior disk) := by rwa [closure_interior_disk]
      exact ((mem_closure_iff_frequently.mp this).and_eventually hs).mono
        fun _ ⟨hy, h⟩ => ⟨diskZ_pos.mpr hy, s.nonneg (h (interior_subset hy))⟩
    obtain ⟨q, -, hq⟩ := exists_pos_div (M := flat 3) le_rfl (by decide)
      (Eventually.of_forall reg_flat) (Eventually.of_forall cd_diskZ)
      (hc.eventually hx) (jac_diskZ_ne he) (s.transverse hx hz') he hzero hpos
    filter_upwards [hq] with y h
    change 0 ≤ (W.Ω ∘ σ) y ↔ _
    rw [h.2, mul_nonneg_iff_of_pos_left h.1, diskZ_nonneg]
  · filter_upwards [isOpen_interior.eventually_mem (diskZ_pos.mp hp),
      mem_nhdsWithin_iff_eventually.mp hb] with y hy hs
    exact iff_of_true (s.nonneg (hs (interior_subset hy))) (interior_subset hy)

private lemma align_submersion {w : V 3} {r : V 3 → ℝ} (hk : 1 ≤ k)
    (hc : ∀ᶠ y in 𝓝 w, CdAt (flat 3) line k r y)
    (hd : jac (flat 3) line r w ≠ 0) (he : r w = 0) (hz : diskZ z = 0) :
    ∃ a, a z = w ∧ (jac (flat 3) (flat 3) a z).det ≠ 0 ∧
      (∀ᶠ y in 𝓝 z, CdAt (flat 3) (flat 3) k a y) ∧ r ∘ a =ᶠ[𝓝 z] diskZ := by
  obtain ⟨i, hi, -, ci, ei⟩ := exists_chart_coord hk (Eventually.of_forall reg_flat)
    hc hd univ_mem
  obtain ⟨j, hj, -, cj, ej⟩ := exists_chart_coord hk (Eventually.of_forall reg_flat)
    (Eventually.of_forall cd_diskZ) (jac_diskZ_ne hz) univ_mem
  let J (y : V 3) := j y + (i w - j z)
  have hjz : J z = i w := add_sub_cancel _ _
  have hc : ∀ᶠ y in 𝓝 z, CdAt (flat 3) (flat 3) k J y := by
    filter_upwards [j.open_source.eventually_mem hj] with y hy
    exact (cj.cdAt hy).add cdAt_const
  have ht := hc.self_of_nhds.continuousAt.eventually (i.open_target.eventually_mem
    (hjz.symm ▸ i.map_source hi))
  refine ⟨i.symm ∘ J, by rw [Function.comp_apply, hjz, i.left_inv hi], ?_, ?_, ?_⟩
  · rw [jac_comp (M := flat 3) _ ((ci.of_le hk).symm_cdAt ht.self_of_nhds)
      (hc.self_of_nhds.of_le hk), Matrix.det_mul]
    apply mul_ne_zero ((ci.of_le hk).det_jac_symm_ne ht.self_of_nhds)
    unfold J
    rw [(((cj.cdAt hj).hasJacAt hk).add hasJacAt_const).jac, add_zero]
    exact (cj.of_le hk).det_jac_ne hj
  · filter_upwards [ht, hc] with y hy hc using (ci.symm_cdAt hy).comp _ hc
  · filter_upwards [ht] with y hy
    rw [Function.comp_apply, Function.comp_apply, ← ei, i.right_inv hy]
    simp only [J, Pi.add_apply, Pi.sub_apply, ei, ej, he, hz, sub_zero, add_zero]

variable {x : M}

lemma Basic.exists_spacelike (h : W.Basic k U) (hx : x ∈ U) :
    ∃ σ : V 3 → M, σ 0 = x ∧ (W.h.first (flat 3) σ 0).PosDef ∧
      ∀ᶠ y in 𝓝 0, CdAt (flat 3) M k σ y := by
  obtain ⟨_, A⟩ := (h.good hx).exists_posDef_pull
  obtain ⟨_, ht⟩ := (h.good hx).exists_time
  obtain ⟨_, ho, hs, hr⟩ := h.reg.of_le le_self_add
  obtain ⟨i, hi, -, ei, ci, di⟩ :=
    exists_chart_with_jac ho hr (hs hx) ((h.good hx).prepend_det_ne A ht)
  have hs : (i.symm ∘ tx 0) 0 = x := by rw [Function.comp_apply, tx_zero_zero, ← ei, i.left_inv hi]
  have hm : tx 0 0 ∈ i.target := by rw [tx_zero_zero, ← ei]; exact i.map_source hi
  refine ⟨i.symm ∘ tx 0, hs, ?_, ?_⟩
  · rw [Lor.first, Mfd.pullback, hs,
      jac_comp _ ((ci.of_le h.one_le).symm_cdAt hm) (cd_tx 0 0), jac_tx, tx_zero_zero, di,
      prependCol_mul_sliceIncl]
    exact A
  · filter_upwards [(cd_tx (k := k) 0 0).continuousAt.eventually
      (i.open_target.eventually_mem hm)] with y hy
    exact (ci.symm_cdAt hy).comp _ (cd_tx 0 _)

lemma Dirichlet.exists_aligned (h : W.Dirichlet k U) (hx : x ∈ U) :
    ∃ z ∈ disk, ∃ σ, σ z = x ∧ (W.h.first (flat 3) σ z).PosDef ∧
      (∀ᶠ y in 𝓝 z, CdAt (flat 3) M k σ y) ∧
      (∀ᶠ y in 𝓝 z, 0 ≤ W.Ω (σ y) ↔ y ∈ disk) := by
  obtain ⟨σ, rfl, hp, hc⟩ := h.exists_spacelike hx
  rcases h.dichotomy hx with hx' | hx'
  · have hz := zero_mem_interior_disk
    refine ⟨_, interior_subset hz, σ, rfl, hp, hc, ?_⟩
    filter_upwards [isOpen_interior.eventually_mem hz,
      hc.self_of_nhds.continuousAt.eventually (isOpen_interior.eventually_mem hx')]
      with y hy hy'
    exact iff_of_true (h.pos hy').le (interior_subset hy)
  · inhabit (sph 2).carrier
    let p : sph 2 := default
    have hr : ∀ᶠ y in 𝓝 (0 : V 3), CdAt (flat 3) line k (W.Ω ∘ σ) y := by
      filter_upwards [hc, hc.self_of_nhds.continuousAt.eventually
        (h.cdNear.eventually hx)] with _ ha hb using hb.comp _ ha
    obtain ⟨a, ha, hd, ca, ea⟩ := align_submersion h.one_le hr
      (h.section_transverse hx' (hc.self_of_nhds.of_le h.one_le) hp)
      hx'.2 (diskZ_zero.mpr p.2)
    rw [← ha] at hc hp
    refine ⟨_, sphere_mem_disk p, σ ∘ a, congrArg σ ha, ?_, ?_, ?_⟩
    · rw [first_precomp W.h (hc.self_of_nhds.of_le h.one_le)
        (ca.self_of_nhds.of_le h.one_le)]
      exact hp.pull_of_det_ne hd
    · filter_upwards [ca, ca.self_of_nhds.continuousAt.eventually hc]
        with _ ha hb using hb.comp _ ha
    · filter_upwards [ea] with y he
      change 0 ≤ ((W.Ω ∘ σ) ∘ a) y ↔ _
      rw [he, diskZ_nonneg]

lemma Local.good_patch (h : W.Local k U) (hx : x ∈ U) :
    ∃ O, RelOpen O U ∧ x ∈ O ∧ W.Good k O := by
  obtain ⟨A, hA, hs⟩ := (h.around.mono (singleton_subset_iff.mpr hx)).good_margin
    isCompact_singleton ((injOn_singleton ..).mono face_subset)
  have ho := hA.isOpen.inter h.isOpen
  exact ⟨A ∩ U, ho.mono inter_subset_right h.isOpen.subset, ⟨hs rfl, hx⟩,
    hA.mono (ho.mono inter_subset_left hA.isOpen.subset)⟩

variable [CurvatureAPI] [Lor.PathCalc]

/-- Obtain coordinates threaded at a point (time coordinate temporal,
vertical vector timelike) and straightening the given surface.
Alignment ensures these are cylinder coordinates. -/
lemma Local.straighten (h : W.Local k U) (hm : σ z ∈ U)
    (hc : ∀ᶠ y in 𝓝 z, CdAt (flat 3) M k σ y)
    (hp : (W.h.first (flat 3) σ z).PosDef)
    (ha : ∀ᶠ y in 𝓝 z, 0 ≤ W.Ω (σ y) ↔ y ∈ disk)
    (a : ℝ) (hl : 2 ≤ l) (hk : l + 1 ≤ k) :
    ∃ (Q : Wall (flat 4)), ∃ D f, tx a z ∈ D ∧ RelOpen D tube ∧ Q.Good l D ∧
      Q.h.TemporalAt (fun p : V 4 => p 0) (tx a z) ∧ Q.h.time (tx a z) (tx 1 0) ∧
      Q.Emb W l D U f ∧ f ∘ tx a =ᶠ[𝓝 z] σ := by
  obtain ⟨e, se, he⟩ := h.thread hm hc hp a
  obtain ⟨O, ho, hx, hO⟩ := h.good_patch hm
  let Q := W.pullback (flat 4) e.symm
  have hiff : ∀ᶠ p in 𝓝 (tx a z), (e.symm p ∈ O ↔ p ∈ tube) := by
    have ht : Tendsto sp (𝓝 (tx a z)) (𝓝 z) := by
      simpa only [sp_tx] using continuous_sp.tendsto (tx a z)
    filter_upwards [(e.continuousAt_symm se.mem).eventually (hO.eventually
      (se.center.symm ▸ hx)), he, ht.eventually ha] with p h₁ h₂ h₃
    rw [h₁, h₂, h₃, mem_tube]
  obtain ⟨S, hS, os, hxS⟩ := mem_nhds_iff.mp
    (hiff.and (e.open_target.eventually_mem se.mem))
  let D := (e.symm ⁻¹' O) ∩ S
  have hd : RelOpen D (e.symm ⁻¹' O) := (RelOpen.refl _).inter_open os
  have hd' : RelOpen D tube := by
    have eq : D = tube ∩ S := Set.ext fun p =>
      and_congr_left (fun hp => (hS hp).1)
    exact eq.symm ▸ (RelOpen.refl tube).inter_open os
  have hs : D ⊆ e.target := fun _ hp => (hS hp.2).2
  have hz : tx a z ∈ D := ⟨show e.symm _ ∈ O by rwa [se.center], hxS⟩
  have cd : CdNear (flat 4) M (l + 1) e.symm D :=
    ⟨_, e.open_target, hs, (se.chart.of_le hk).2⟩
  have det := fun p (hp : p ∈ D) => (se.chart.of_le h.one_le).det_jac_symm_ne (hs hp)
  have hw := hO.of_le hl (le_self_add.trans hk)
  have hq : Q.Basic l D := hw.toBasic.pullback reg_flat hd cd det
  have i : Q.Emb W l D O e.symm :=
    ⟨hw.pullback_imm reg_flat hd cd det, e.symm.injOn.mono hs⟩
  refine ⟨Q, D, e.symm, hz, hd', hw.transfer hq i, ?_, ?_,
    i.restrict subset_rfl ho.subset, se.eq⟩
  · have ht := i.temporalAt hq hw.toBasic hz (se.center.symm ▸ se.temporal)
    have eq : (fun p : V 4 => p 0) =ᶠ[𝓝 (tx a z)] (fun x => e x 0) ∘ e.symm :=
      (e.open_target.eventually_mem se.mem).mono fun _ hp => congrFun (e.right_inv hp).symm 0
    exact ⟨cd_eval 0 _, by rw [jac_congr eq]; exact ht.pos⟩
  · rw [← i.time_iff hq hw.toBasic hz, se.center]
    exact se.time

end Wall
end

/-! ## Comparing local clocks -/

section

structure SameSign (x y : ℝ) : Prop where
  pos : 0 < x ↔ 0 < y
  neg : x < 0 ↔ y < 0

namespace SameSign

variable {x y w : ℝ}

lemma refl (x : ℝ) : SameSign x x := ⟨.rfl, .rfl⟩

lemma symm (h : SameSign x y) : SameSign y x := ⟨h.pos.symm, h.neg.symm⟩

lemma trans (h : SameSign x y) (h' : SameSign y w) : SameSign x w :=
  ⟨h.pos.trans h'.pos, h.neg.trans h'.neg⟩

lemma nonneg (h : SameSign x y) : 0 ≤ x ↔ 0 ≤ y := by
  rw [← not_lt, h.neg, not_lt]

lemma nonpos (h : SameSign x y) : x ≤ 0 ↔ y ≤ 0 := by
  rw [← not_lt, h.pos, not_lt]

lemma zero (h : SameSign x y) : x = 0 ↔ y = 0 := by
  rw [le_antisymm_iff, h.nonneg, h.nonpos, ← le_antisymm_iff]

private lemma of_estimate {d : ℝ} (hd : 0 < d) (h : |x - y*d| ≤ d/2 * |y|) :
    SameSign x y := by
  rcases lt_trichotomy y 0 with hy | rfl | hy
  · rw [abs_of_neg hy] at h
    have hx : x < 0 := by
      linarith only [(abs_le.mp h).2, mul_neg_of_neg_of_pos hy hd]
    exact ⟨iff_of_false hx.asymm hy.asymm, iff_of_true hx hy⟩
  · simp only [zero_mul, sub_zero, abs_zero, mul_zero, abs_nonpos_iff] at h
    exact h.symm ▸ SameSign.refl _
  · rw [abs_of_pos hy] at h
    have hx : 0 < x := by
      linarith only [(abs_le.mp h).1, mul_pos hy hd]
    exact ⟨iff_of_true hx hy, iff_of_false hx.asymm hy.asymm⟩

end SameSign

private lemma sign_coord {T : V 4 → ℝ} {p : V 4} (hp : p 0 = 0)
    (hc : CdAt (flat 4) line 1 T p)
    (hd : 0 < (jac (flat 4) line T p *ᵥ tx 1 0) 0) :
    ∀ᶠ q in 𝓝 p, T (tx 0 (sp q)) = 0 → SameSign (T q) (q 0) := by
  rw [jac_mulVec] at hd
  change 0 < fderiv ℝ T p (tx 1 0) at hd
  have hh := (((cdAt_iff_contDiffAt (flat 4) line).mp hc).hasStrictFDerivAt
    (by decide)).isLittleO.bound (half_pos hd)
  have ht : Tendsto (fun q => tx 0 (sp q)) (𝓝 p) (𝓝 p) := by
    have hc : Continuous (fun q : V 4 => tx 0 (sp q)) :=
      continuous_const.tx continuous_sp
    have he := hc.tendsto p
    rwa [show tx 0 (sp p) = p by rw [← hp, tx_sp]] at he
  filter_upwards [(tendsto_id.prodMk_nhds ht).eventually hh] with q h he
  have hq : q - tx 0 (sp q) = q 0 • tx 1 0 := by
    conv_lhs => lhs; rw [← tx_sp q]
    rw [← tx_sub, ← tx_smul, sub_zero, sub_self, mul_one, smul_zero]
  apply SameSign.of_estimate hd
  simpa only [id_eq, he, sub_zero, hq, map_smul, smul_eq_mul, norm_smul,
    norm_tx, norm_zero, norm_one, max_eq_left zero_le_one, mul_one, Real.norm_eq_abs] using h

namespace SurfaceChart
variable {g : Lor M} {e : OpenPartialHomeomorph M (V 4)}
    (s : SurfaceChart g k σ 0 z e)
include s

lemma tendsto : Tendsto e (𝓝 (σ z)) (𝓝 (tx 0 z)) := by
  rw [← s.comp.eq_of_nhds]
  exact (e.continuousAt s.source).tendsto

lemma tendsto_sp : Tendsto (sp ∘ e) (𝓝 (σ z)) (𝓝 z) := by
  have hs := continuous_sp.tendsto (tx 0 z)
  rw [sp_tx] at hs
  exact hs.comp s.tendsto

lemma sign (hk : 1 ≤ k) (hg : (g.cone (σ z)).Good) {t : M → ℝ}
    (ht : g.TemporalAt t (σ z)) :
    ∀ᶠ y in 𝓝 (σ z), t (σ (sp (e y))) = 0 →
      SameSign (t y) (e y 0) ∧ (t y = 0 → σ (sp (e y)) = y) := by
  have ce := (s.chart.of_le hk).symm_cdAt s.mem
  have ct : CdAt M line 1 t (e.symm (tx 0 z)) := by rw [s.center]; exact ht.cdAt
  have hd : 0 < (jac (flat 4) line (t ∘ e.symm) (tx 0 z) *ᵥ tx 1 0) 0 := by
    rw [jac_comp _ ct ce, s.center, ← Matrix.mulVec_mulVec]
    exact ht.pos _ (hg.causal_of_time s.time) (hg.ne_zero s.time)
  have hh := sign_coord (tx_zero 0 z) (ct.comp _ ce) hd
  filter_upwards [s.tendsto.eventually hh, s.tendsto_sp.eventually s.eq,
    e.open_source.eventually_mem s.source] with y h he hy hz
  have he : e.symm (tx 0 (sp (e y))) = σ (sp (e y)) := he
  rw [Function.comp_apply, Function.comp_apply, he, e.left_inv hy] at h
  refine ⟨h hz, fun hw => ?_⟩
  rw [← he, ← (h hz).zero.mp hw, tx_sp, e.left_inv hy]

lemma compare (hk : 1 ≤ k) (hg : (g.cone (σ z)).Good) {t u : M → ℝ}
    (ht : g.TemporalAt t (σ z)) (hu : g.TemporalAt u (σ z))
    (het : ∀ᶠ w in 𝓝[B] z, t (σ w) = 0)
    (heu : ∀ᶠ w in 𝓝[B] z, u (σ w) = 0) :
    ∀ᶠ y in 𝓝 (σ z), sp (e y) ∈ B →
      SameSign (t y) (u y) ∧ (t y = 0 → y ∈ σ '' B) := by
  filter_upwards [s.sign hk hg ht, s.sign hk hg hu, s.tendsto_sp.eventually
    (eventually_nhdsWithin_iff.mp (het.and heu))] with y ht hu he hy
  obtain ⟨ht, hz⟩ := ht (he hy).1
  exact ⟨ht.trans (hu (he hy).2).1.symm, fun he => ⟨_, hy, hz he⟩⟩

end SurfaceChart

variable {g : Lor M} {t u : M → ℝ}

lemma local_clock_compare (hk : 1 ≤ k) (hg : g.Regular k U) (hm : σ z ∈ U)
    (hc : ∀ᶠ y in 𝓝 z, CdAt (flat 3) M k σ y)
    (hp : (g.first (flat 3) σ z).PosDef)
    (ht : g.TemporalAt t (σ z)) (hu : g.TemporalAt u (σ z))
    (het : ∀ᶠ w in 𝓝 z, t (σ w) = 0)
    (heu : ∀ᶠ w in 𝓝 z, u (σ w) = 0) (hb : B ∈ 𝓝 z) :
    ∀ᶠ y in 𝓝 (σ z), SameSign (t y) (u y) ∧ (t y = 0 → y ∈ σ '' B) := by
  obtain ⟨e, se⟩ := exists_surfaceChart hk hg hm hc hp 0
  filter_upwards [se.compare hk (hg.good _ hm) ht hu (het.filter_mono nhdsWithin_le_nhds)
    (heu.filter_mono nhdsWithin_le_nhds), se.tendsto_sp.eventually
      (eventually_mem_set.mpr hb)] with _ h he using h he

namespace Wall

lemma Section.clock_compare (s : W.Section k B σ) (hz : z ∈ B)
    (ht : W.Clock σ z t) (hu : W.Clock σ z u) :
    ∀ᶠ y in 𝓝 (σ z), SameSign (t y) (u y) := by
  obtain ⟨_, h, hs⟩ := s.around
  obtain ⟨_, ho, hg⟩ := h.regularNear
  exact (local_clock_compare h.one_le hg (ho (hs ⟨z, hz, rfl⟩)) (s.cd.eventually hz)
    (s.spacelike _ hz) ht.1 hu.1 ht.2 hu.2 univ_mem).mono fun _ h => h.1

lemma Section.clock_compare_within (s : W.Section k B σ) (hz : z ∈ B)
    (ht : W.h.TemporalAt t (σ z)) (hu : W.h.TemporalAt u (σ z))
    (het : ∀ᶠ w in 𝓝[B] z, t (σ w) = 0)
    (heu : ∀ᶠ w in 𝓝[B] z, u (σ w) = 0)
    (ha : ∀ᶠ w in 𝓝 z, 0 ≤ W.Ω (σ w) → w ∈ B) :
    ∀ᶠ y in 𝓝 (σ z), 0 ≤ W.Ω y →
      SameSign (t y) (u y) ∧ (t y = 0 → y ∈ σ '' B) := by
  obtain ⟨_, h, hs⟩ := s.around
  have hx := hs (mem_image_of_mem σ hz)
  obtain ⟨e, se, he⟩ := h.thread hx (s.cd.eventually hz) (s.spacelike _ hz) 0
  filter_upwards [se.compare h.one_le (h.good hx) ht hu het heu, se.tendsto_sp.eventually ha,
    se.tendsto.eventually he, e.open_source.eventually_mem se.source] with y h ha he hy hw
  exact h (ha (he.mp (by rwa [e.left_inv hy])))

lemma Span.align_disk (s : W.Span σ) (hz : z ∈ disk) :
    ∀ᶠ w in 𝓝 z, (0 ≤ W.Ω (σ w) ↔ w ∈ disk) :=
  s.align hz self_mem_nhdsWithin fun p _ => s.toFace p

lemma Span.clock_compare_disk (s : W.Span σ) (hz : z ∈ disk)
    (ht : W.h.TemporalAt t (σ z)) (hu : W.h.TemporalAt u (σ z))
    (het : ∀ᶠ w in 𝓝[disk] z, t (σ w) = 0)
    (heu : ∀ᶠ w in 𝓝[disk] z, u (σ w) = 0) :
    ∀ᶠ y in 𝓝 (σ z), 0 ≤ W.Ω y →
      SameSign (t y) (u y) ∧ (t y = 0 → y ∈ σ '' disk) :=
  s.clock_compare_within hz ht hu het heu ((s.align_disk hz).mono fun _ h => h.mp)

end Wall

end

end
end

end OAI.MathematicalPhysics.VacuumCollapse.SmoothBranching.ADS
