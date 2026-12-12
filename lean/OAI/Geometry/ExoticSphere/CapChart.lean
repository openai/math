import OAI.Geometry.ExoticSphere.SeparatingCollar
import OAI.Geometry.Skein.ParallelTori
import OAI.Geometry.Skein.TubeEvaluation

/-!
A chart extending the cap parametrization across its rim locates two disjoint parallel push-offs. `Edge25` is the oriented edge from seam 2 to seam 5.
-/

namespace OAI.Geometry.ExoticSphere

open scoped ContDiff _root_.Manifold _root_.Topology Function
open Set Filter Function _root_.Topology TopologicalSpace Manifold.PartialDiffeomorph Skein

noncomputable section
open ExoticSphere Manifold.Gluing CapGluing
open Manifold.Surface BoundaryFraming Lattice.CollarWidth
open Cap
namespace CapChart

open Bars Bars.Pairing Manifold.TorusGluing BoundaryFraming.AlternatingStrips
open OpenPartialHomeomorph (univUnitBall)

open scoped Classical in
def extendedParam (p : Manifold.TorusModel.Tube) : CappedManifold :=
 if i : p.2 ∈ closedUnitDisk then capGluing.j (componentInclusion 3 (p.1, ⟨p.2, i⟩))
 else let q := invFun thickness.inward p.2
      capGluing.tube (componentInclusion 3 (p.1, q.1), q.2)

lemma extendedParam_disc {z : Manifold.TorusModel.Torus} (u : closedUnitDisk) :
  extendedParam (z,u)=capGluing.j (componentInclusion 3 (z,u)) := by classical exact dite_eq_left u.2

lemma extendedParam_interior (p : Manifold.TorusModel.Tube) :
  extendedParam (p.1, univUnitBall p.2) = capGluing.tubeMap 3 p :=
 (extendedParam_disc (thickness.collaredDisk.inner.f (TubeEmbedding.toOpenDisc p.2))).trans
   (Presentation.markedTubes_apply capGluing 3 p).symm

lemma ring_inj : Injective thickness.inward :=
 thickness.oneSidedRegion.open_emb.injective

lemma ring_mem_disc (u : Circle×Band) : thickness.inward u ∈ closedUnitDisk ↔ 0 ≤ u.2.val :=
 thickness.oneSidedRegion.mem_iff ..

lemma extendedParam_collar (p : Manifold.TorusModel.Torus) (u : Circle×Band) :
   extendedParam (p, thickness.inward u) = capGluing.tube (componentInclusion 3 (p, u.1), u.2) := by
 classical
 rcases u with ⟨u, t⟩
 by_cases i : thickness.inward (u, t) ∈ closedUnitDisk
 · have b := (ring_mem_disc (u, t)).mp i
   let q : Half := ⟨_, b, t.2.2⟩
   rw [extendedParam_disc (⟨_, i⟩ : closedUnitDisk)]
   exact (capGluing.tube_pos (componentInclusion 3 (p, u)) q).symm
 unfold extendedParam;rw [dite_eq_right i]
 rw [leftInverse_invFun ring_inj (u, t)]

def extendedDisc := unitDiskInterior ∪ Set.range thickness.inward

lemma isOpen_extendedDisc : IsOpen extendedDisc :=
 openUnitDisk.2.union thickness.oneSidedRegion.open_emb.isOpen_range

lemma disc_subset_extendedDisc : closedUnitDisk ⊆ extendedDisc := fun x i => by
 by_cases w : x ∈ (range fun t => thickness.inward (t, 0))
 · obtain ⟨z, e⟩ := w; exact .inr ⟨_, e⟩
 exact .inl (thickness.disk_diff_rim ▸ And.intro i w)

lemma localDiffeomorph_extendedParam {p x} (w : x ∈ extendedDisc) :
    (torusAtlas.prod planeStructure).LocalDiffeoAt capGluing.atlas extendedParam (p, x) := by
 rcases w with w|⟨u,rfl⟩
 · let a := univUnitBall (E := ℂ)
   have b : planeStructure.LocalDiffeo planeStructure a := by
    let f : planeStructure.PartialDiffeo planeStructure := {
      __ := a
      contMDiffOn_toFun := (OpenPartialHomeomorph.contDiff_univUnitBall (E := ℂ)).contDiffOn.contMDiffOn
      contMDiffOn_invFun := (OpenPartialHomeomorph.contDiffOn_univUnitBall_symm (E := ℂ)).contMDiffOn }
    exact fun x => SmoothStructure.localDiffeoAt_of_partial f (mem_univ _)
   let P := Prod.map (id (α := Manifold.TorusModel.Torus)) a
   rw [←a.right_inv w]
   apply SmoothStructure.LocalDiffeoAt.cancel_right
     ((SmoothStructure.LocalDiffeo.prod torusAtlas.id_local b) (p, a.symm x))
   erw [show extendedParam ∘ Prod.map id a = capGluing.tubeMap 3 from funext extendedParam_interior]
   exact capGluing.isLocalDiffeomorph_tubeMap _ _
 apply SmoothStructure.LocalDiffeoAt.cancel_right
   ((SmoothStructure.LocalDiffeo.prod torusAtlas.id_local thickness.localDiffeomorph_inward) (p, u))
 let S := threeTorus.atlas
 have r : S.LocalDiffeo boundaryTori.atlas (componentInclusion 3) :=
   SmoothStructure.LocalDiffeo.comp (SmoothStructure.localDiffeo_inr S S) (SmoothStructure.LocalDiffeo.comp (SmoothStructure.localDiffeo_inr S (S.sum S)) (SmoothStructure.localDiffeo_inr S (S.sum (S.sum S))))
 let y := (SmoothStructure.prodAssoc torusAtlas circleStructure bandAtlas).symm
 erw [show extendedParam ∘ Prod.map id thickness.inward = capGluing.tube ∘
     (Prod.map (componentInclusion 3) id ∘ y) from funext fun x => extendedParam_collar ..]
 have k : (torusAtlas.prod (circleStructure.prod bandAtlas)).LocalDiffeo (S.prod bandAtlas) y :=
   y.isLocalDiffeomorph
 exact SmoothStructure.LocalDiffeo.comp (SmoothStructure.LocalDiffeo.comp k
     (SmoothStructure.LocalDiffeo.prod r bandAtlas.id_local)) capGluing.compatible_atlas.tube_local
   _

lemma not_mem_cap_of_not_mem_disc {u : Circle×Band} (h : thickness.inward u ∉ closedUnitDisk)
    (z : Manifold.TorusModel.Torus) :
    extendedParam (z, thickness.inward u) ∉ range capGluing.j := by
 rw [extendedParam_collar]
 rcases u with ⟨u, t⟩
 have k : t.val < 0 := lt_of_not_ge (mt (ring_mem_disc (u, t)).mpr h)
 let a : Half := ⟨-t.val, neg_nonneg.mpr k.le, by linarith [t.2.1]⟩
 erw [show (u, t).2 = Band.neg a from Subtype.ext (neg_neg _).symm, capGluing.tube_neg]
 intro r
 obtain ⟨b, e⟩ := (capGluing.pushout.mem_right_iff _).mp r
 obtain ⟨_, v⟩ :=
   Prod.mk.inj ((CapGluing.framedExterior Exterior.attachment).collar.emb.injective (show
   (CapGluing.framedExterior Exterior.attachment).collar.map (b, (0 : Half)) = _ from e))
 have j : 0 = -t.val := congrArg Subtype.val v
 linarith

lemma injOn_extendedParam : InjOn extendedParam (univ×ˢextendedDisc) := by
  have m {x}(p) (h : x ∈ extendedDisc) (u : x ∉ closedUnitDisk) :
      extendedParam (p, x) ∉ range capGluing.j := by
    rcases h with h| ⟨a,rfl⟩
    · exact (u ((mem_closedUnitDisk x).mpr (mem_openDisk.mp h).le)).elim
    exact not_mem_cap_of_not_mem_disc u _
  rintro ⟨p, x⟩ hp ⟨q, y⟩ hq e
  by_cases v : x ∈ closedUnitDisk
  · rw [extendedParam_disc ⟨_, v⟩] at e
    by_cases r : y ∈ closedUnitDisk
    · rw [extendedParam_disc ⟨_, r⟩] at e
      exact congrArg (Prod.map (id (α := Manifold.TorusModel.Torus)) Subtype.val)
        (TubeEmbedding.component_injective _ (capGluing.pushout.closed_right.injective e))
    exact (m q hq.2 r ⟨_, e⟩).elim
  by_cases r : y ∈ closedUnitDisk
  · rw [extendedParam_disc ⟨_, r⟩] at e; exact (m p hp.2 v ⟨_, e.symm⟩).elim
  have a : x ∈ range thickness.inward :=
    hp.2.resolve_left (fun w => v ((mem_closedUnitDisk x).mpr (mem_openDisk.mp w).le))
  have b : y ∈ range thickness.inward :=
    hq.2.resolve_left (fun w => r ((mem_closedUnitDisk y).mpr (mem_openDisk.mp w).le))
  obtain ⟨⟨u, t⟩, rfl⟩ := a; obtain ⟨⟨w, d⟩, rfl⟩ := b
  rw [extendedParam_collar, extendedParam_collar] at e
  obtain ⟨e, (rfl : t = d)⟩ := Prod.mk.inj (capGluing.isOpenEmbedding_tube.injective e)
  obtain ⟨rfl, (rfl : u = w)⟩ := Prod.mk.inj (TubeEmbedding.component_injective _ e)
  rfl

private def tubeEquiv :
    Diffeomorph 𝓘(ℝ, TubeModel) Manifold.TorusModel.I₄ TorusTube Manifold.TorusModel.Tube ∞ := by

  refine {
    toEquiv := Equiv.prodCongr (Equiv.refl Torus) toPlane.toLinearEquiv.toEquiv
    contMDiff_toFun := ?_
    contMDiff_invFun := ?_ }
  · have e :
        ContMDiff (((𝓡 1).prod (𝓡 1)).prod (𝓡 2)) Manifold.TorusModel.I₄ ∞
          (fun p : Manifold.TorusModel.Torus × Skein.Euclidean 2 => (p.1, toPlane p.2)) :=
      contMDiff_fst.prodMk (toPlane.contDiff.contMDiff.comp contMDiff_snd)
    rw [← modelWithCornersSelf_prod] at e
    replace e : ContMDiff (𝓘(ℝ, TorusModel).prod (𝓡 2)) Manifold.TorusModel.I₄ ∞ (fun p : TorusTube => (p.1, toPlane p.2)) := e
    rw [← modelWithCornersSelf_prod] at e
    exact e
  have e :
      ContMDiff Manifold.TorusModel.I₄ (((𝓡 1).prod (𝓡 1)).prod (𝓡 2)) ∞
        (fun p : Manifold.TorusModel.Torus × ℂ => (p.1, toPlane.symm p.2)) :=
    contMDiff_fst.prodMk (toPlane.symm.contDiff.contMDiff.comp contMDiff_snd)
  rw [← modelWithCornersSelf_prod] at e
  replace e : ContMDiff Manifold.TorusModel.I₄ (𝓘(ℝ, TorusModel).prod (𝓡 2)) ∞ (fun p : Manifold.TorusModel.Tube => (p.1, toPlane.symm p.2)) := e
  rw [← modelWithCornersSelf_prod] at e
  exact e

def chartDomain := tubeEquiv ⁻¹' (univ ×ˢ extendedDisc)

def parametrization : TorusTube→CappedManifold := extendedParam ∘ tubeEquiv

lemma isOpen_chartDomain : IsOpen chartDomain :=
  tubeEquiv.continuous.isOpen_preimage _ (isOpen_univ.prod isOpen_extendedDisc)

lemma isLocalDiffeomorphAt_parametrization {x} (h : x ∈ chartDomain) :
 IsLocalDiffeomorphAt 𝓘(ℝ, TubeModel) (𝓡 4) ∞ parametrization x := by

   let y := tubeEquiv x
   let a : IsLocalDiffeomorphAt Manifold.TorusModel.I₄ Manifold.TorusModel.I₄ ∞ extendedParam y :=
     (IsLocalDiffeomorphAt.comp _ _
      (show (torusAtlas.prod planeStructure).LocalDiffeoAt capGluing.atlas extendedParam y from localDiffeomorph_extendedParam (p := y.1) h.2) (capGluing.isLocalDiffeomorph_id (extendedParam y)))
   exact (tubeEquiv.isLocalDiffeomorph x).comp _ _ (a.comp _ _ (changeModel.isLocalDiffeomorph _))

def chart : Manifold.SmoothPartialEquiv TubeModel AmbientSpace TorusTube CappedManifold := by
 let Z := chartDomain
 have j : InjOn parametrization Z :=
   fun _ a _ b k => tubeEquiv.injective (injOn_extendedParam a b k)
 let r := invFunOn parametrization Z
 have d : InvOn r parametrization Z (parametrization '' Z) := ⟨j.leftInvOn_invFunOn, by rintro _ ⟨x, k, rfl⟩;exact congrArg _ (j.leftInvOn_invFunOn k)⟩
 refine {
   toFun := parametrization
   invFun := r
   source := Z
   target := parametrization '' Z
   open_source := isOpen_chartDomain
   open_target := ?_
   map_source' := mapsTo_image ..
   map_target' := fun y h => ?_
   left_inv' := d.1
   right_inv' := d.2
   contMDiffOn_toFun := fun _ h => (isLocalDiffeomorphAt_parametrization h).contMDiffAt.contMDiffWithinAt
   contMDiffOn_invFun := ?_ }
 all_goals try { obtain ⟨x, k, e⟩ := h; rw [← e, d.1 k];exact k}
 · apply isOpen_iff_mem_nhds.mpr; rintro _ ⟨x, k, rfl⟩
   let l := isLocalDiffeomorphAt_parametrization k
   filter_upwards [l.localInverse.open_source.mem_nhds l.localInverse_mem_source,
    l.localInverse_contMDiffAt.continuousAt (isOpen_chartDomain.mem_nhds
    (show l.localInverse (parametrization x) ∈ chartDomain from
      by rw[l.localInverse_left_inv l.localInverse_mem_target]; exact k))] with y e t
   exact ⟨_, t, l.localInverse_right_inv e⟩
 · rintro _ ⟨x, k, rfl⟩
   let l := isLocalDiffeomorphAt_parametrization k
   apply ContMDiffAt.contMDiffWithinAt
   refine l.localInverse_contMDiffAt.congr_of_eventuallyEq ?_
   filter_upwards [l.localInverse.open_source.mem_nhds l.localInverse_mem_source,
    l.localInverse_contMDiffAt.continuousAt (isOpen_chartDomain.mem_nhds
    (show l.localInverse (parametrization x) ∈ chartDomain from
      by rw[l.localInverse_left_inv l.localInverse_mem_target]; exact k))] with y e t
   exact (congrArg r (l.localInverse_right_inv e).symm).trans (d.1 t)

lemma disc_subset_source : univ×ˢ(toPlane ⁻¹' closedUnitDisk) ⊆ chart.source :=
  fun _ k => ⟨k.1, disc_subset_extendedDisc k.2⟩

lemma chart_apply (z : Manifold.TorusModel.Torus) (u : Skein.Euclidean 2) :
    chart (z, u) = extendedParam (z, toPlane u) := rfl

lemma chart_ring (z : Manifold.TorusModel.Torus) (y : Circle×Band) :
   chart (z, toPlane.symm (thickness.inward y)) = capGluing.tube (componentInclusion 3 (z, y.1),
       y.2) := by
 rw [chart_apply, toPlane.apply_symm_apply, extendedParam_collar]

lemma chart_eq_tube (z : Manifold.TorusModel.Torus) (y : Skein.Euclidean 2) :
 chart (z, toPlane.symm (univUnitBall (toPlane y))) = tube.chart (z, y) := by
 rw [chart_apply, toPlane.apply_symm_apply, tube_chart_apply]
 exact extendedParam_interior (z, toPlane y)

end CapChart

end

end OAI.Geometry.ExoticSphere

namespace OAI.Geometry.ExoticSphere

open scoped ContDiff _root_.Manifold _root_.Topology Function
open Set Filter Function _root_.Topology Manifold.PartialDiffeomorph Skein Skein.SeparatingCut
noncomputable section
namespace CapChart
open Skein.Isotopy.ParallelTori
open ExoticSphere (CappedManifold)
open Cap
open OpenPartialHomeomorph (univUnitBall)

def normalDisc := toPlane ⁻¹' Manifold.Surface.closedUnitDisk

end CapChart

end

end OAI.Geometry.ExoticSphere

namespace OAI.Geometry.ExoticSphere

open scoped ContDiff _root_.Manifold _root_.Topology Function
open Set Function Manifold.PartialDiffeomorph Skein
open ExoticSphere Manifold.Gluing CapGluing
open Manifold.Surface _root_.OAI.Geometry.ExoticSphere.Lattice Lattice.AttachingRegions BoundaryFraming
  BoundaryFraming.BoundaryCycles Lattice.CollarWidth
open Bars Manifold.TorusGluing BoundaryFraming.AlternatingStrips
open Cap

noncomputable section
namespace CapChart.Edge25
set_option synthInstance.maxSize 8192

def row : CycleIndex := Sum.inr (Sum.inr (Sum.inr (1 : ArcCoordinates.ArcIndex 1)))

lemma row_endpoints :
    pieceAssignment.index row = 8 ∧ source.index 8 = port2 Lattice.Pants.C ∧ target.index 8 = port5 1 := by decide

def angle (t : ClosedBand) := ArcCoordinates.pieceArc (1 : ArcCoordinates.ArcIndex 1) t

def boundaryPoint (x : Manifold.TorusModel.Torus) (t : ClosedBand) : West.Boundary :=
  BoundaryPairing.cylinderMap AttachingRegions.gluing body
    (AttachingRegions.BoundaryGluing.projection West.attachment) (pieceCoord row x t)

def pushOff (t : ClosedBand) (h : Half) : Skein.Euclidean 2 :=
  toPlane.symm (thickness.inward (angle t, Band.pos h))

lemma pushOff_mem_disc (t : ClosedBand) (h : Half) : toPlane (pushOff t h) ∈ closedUnitDisk := by
  unfold pushOff
  rw [toPlane.apply_symm_apply]; exact (ring_mem_disc _).2 h.property.1

lemma pushOff_mem_source (x : Manifold.TorusModel.Torus) (t : ClosedBand) (h : Half) :
    (x, pushOff t h) ∈ chart.source := disc_subset_source ⟨mem_univ _, pushOff_mem_disc ..⟩

lemma injective_pushOff (t : ClosedBand) : Injective (pushOff t) := by
  intro x y h
  have e := Prod.mk.inj (ring_inj (toPlane.symm.injective h))
  exact Subtype.ext (congrArg (fun u : Band => u.val) e.2)

end CapChart.Edge25

end

end OAI.Geometry.ExoticSphere

namespace OAI.Geometry.ExoticSphere

open scoped ContDiff _root_.Manifold _root_.Topology Function
open Set Function Manifold.PartialDiffeomorph Skein Skein.SeparatingCut
open ExoticSphere Manifold.Gluing CapGluing Manifold.Surface Lattice.CollarWidth Bars
  Manifold.TorusGluing BoundaryFraming.AlternatingStrips
open Cap
noncomputable section
namespace CapChart.Edge25
open Skein.Isotopy.ParallelTori
set_option synthInstance.maxSize 8192
set_option maxHeartbeats 1800000
variable (t : ClosedBand) (d : Bool → Half) (hd : d false ≠ d true)

def framedPair : FramedPair chart where
 slice i := ⟨pushOff t (d i), basisOn i, fun z => pushOff_mem_source z t (d i)⟩
 centers_ne h := hd (injective_pushOff t h)

end CapChart.Edge25

end

end OAI.Geometry.ExoticSphere
