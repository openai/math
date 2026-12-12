import OAI.Geometry.ExoticSphere.Lattice.WestBoundary
import OAI.Geometry.ExoticSphere.SlotChart
import OAI.Geometry.Skein.TorusPairIsotopy

/-!
Slot and seam insertions define degree-zero cylinders. Normalizing the phase along an unused collar
line allows the supporting tori to move between heights.
-/

namespace OAI.Geometry.ExoticSphere

open scoped ContDiff _root_.Manifold _root_.Topology Function
open Set Filter Function _root_.Topology TopologicalSpace Manifold.PartialDiffeomorph Skein

noncomputable section
open ExoticSphere Manifold.Gluing CapGluing
open Manifold.Surface BoundaryFraming Lattice.CollarWidth
open Cap
namespace CylinderOperators.CapTube

open Bars Bars.Pairing Manifold.TorusGluing BoundaryFraming.AlternatingStrips
open OpenPartialHomeomorph (univUnitBall)
variable (j : Fin 4)

open scoped Classical in
def capMap (p : Manifold.TorusModel.Tube) : CappedManifold :=
 if i : p.2 ∈ closedUnitDisk then capGluing.j (componentInclusion j (p.1, ⟨p.2, i⟩))
 else let q := invFun thickness.inward p.2
      capGluing.tube (componentInclusion j (p.1, q.1), q.2)

lemma capMap_on_disk {z : Manifold.TorusModel.Torus} (u : closedUnitDisk) :
  capMap j (z,u)=capGluing.j (componentInclusion j (z,u)) := by classical exact dite_eq_left u.2

lemma capMap_chart (p : Manifold.TorusModel.Tube) :
  capMap j (p.1, univUnitBall p.2) = capGluing.tubeMap j p :=
 (capMap_on_disk j (thickness.collaredDisk.inner.f (TubeEmbedding.toOpenDisc p.2))).trans
   (Presentation.markedTubes_apply capGluing j p).symm

lemma injective_ring : Injective thickness.inward :=
 thickness.oneSidedRegion.open_emb.injective

lemma ring_mem_disk (u : Circle×Band) : thickness.inward u ∈ closedUnitDisk ↔ 0 ≤ u.2.val :=
 thickness.oneSidedRegion.mem_iff ..

lemma capMap_on_collar (p : Manifold.TorusModel.Torus) (u : Circle×Band) :
   capMap j (p, thickness.inward u) = capGluing.tube (componentInclusion j (p, u.1), u.2) := by
 classical
 rcases u with ⟨u, t⟩
 by_cases i : thickness.inward (u, t) ∈ closedUnitDisk
 · have b := (ring_mem_disk (u, t)).mp i
   let q : Half := ⟨_, b, t.2.2⟩
   rw [capMap_on_disk j (⟨_, i⟩ : closedUnitDisk)]
   have e := (capGluing.tube_pos (componentInclusion j (p, u)) q).symm
   fin_cases j <;> exact e
 unfold capMap;rw [dite_eq_right i]
 rw [leftInverse_invFun injective_ring (u, t)]

def fiberDomain := unitDiskInterior ∪ Set.range thickness.inward

lemma isOpen_fiberDomain : IsOpen fiberDomain :=
 openUnitDisk.2.union thickness.oneSidedRegion.open_emb.isOpen_range

lemma localDiffeomorph_capMap {p x} (w : x ∈ fiberDomain) :
    (torusAtlas.prod planeStructure).LocalDiffeoAt capGluing.atlas (capMap j) (p, x) := by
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
   erw [show capMap j ∘ Prod.map id a = capGluing.tubeMap j from funext (capMap_chart j)]
   exact capGluing.isLocalDiffeomorph_tubeMap _ _
 apply SmoothStructure.LocalDiffeoAt.cancel_right
   ((SmoothStructure.LocalDiffeo.prod torusAtlas.id_local thickness.localDiffeomorph_inward) (p, u))
 let S := threeTorus.atlas
 have r : S.LocalDiffeo boundaryTori.atlas (componentInclusion j) := by
   let T := S.sum S; let U := S.sum T
   fin_cases j
   · exact SmoothStructure.localDiffeo_inl S U
   · exact SmoothStructure.LocalDiffeo.comp (SmoothStructure.localDiffeo_inl S T)
       (SmoothStructure.localDiffeo_inr S U)
   · exact SmoothStructure.LocalDiffeo.comp (SmoothStructure.localDiffeo_inl S S)
       (SmoothStructure.LocalDiffeo.comp (SmoothStructure.localDiffeo_inr S T)
         (SmoothStructure.localDiffeo_inr S U))
   exact SmoothStructure.LocalDiffeo.comp (SmoothStructure.localDiffeo_inr S S)
     (SmoothStructure.LocalDiffeo.comp (SmoothStructure.localDiffeo_inr S T)
       (SmoothStructure.localDiffeo_inr S U))
 let y := (SmoothStructure.prodAssoc torusAtlas circleStructure bandAtlas).symm
 erw [show capMap j ∘ Prod.map id thickness.inward = capGluing.tube ∘
     (Prod.map (componentInclusion j) id ∘ y) from funext fun x => capMap_on_collar ..]
 have k : (torusAtlas.prod (circleStructure.prod bandAtlas)).LocalDiffeo (S.prod bandAtlas) y :=
   y.isLocalDiffeomorph
 exact SmoothStructure.LocalDiffeo.comp (SmoothStructure.LocalDiffeo.comp k
     (SmoothStructure.LocalDiffeo.prod r bandAtlas.id_local)) capGluing.compatible_atlas.tube_local
   _

lemma collar_outside_cap {u : Circle×Band} (h : thickness.inward u ∉ closedUnitDisk)
    (z : Manifold.TorusModel.Torus) :
    capMap j (z, thickness.inward u) ∉ range capGluing.j := by
 rw [capMap_on_collar]
 rcases u with ⟨u, t⟩
 have k : t.val < 0 := lt_of_not_ge (mt (ring_mem_disk (u, t)).mpr h)
 let a : Half := ⟨-t.val, neg_nonneg.mpr k.le, by linarith [t.2.1]⟩
 erw [show (u, t).2 = Band.neg a from Subtype.ext (neg_neg _).symm, capGluing.tube_neg]
 intro r
 obtain ⟨b, e⟩ := (capGluing.pushout.mem_right_iff _).mp r
 obtain ⟨_, v⟩ :=
   Prod.mk.inj ((CapGluing.framedExterior Exterior.attachment).collar.emb.injective (show
   (CapGluing.framedExterior Exterior.attachment).collar.map (b, (0 : Half)) = _ from e))
 have j : 0 = -t.val := congrArg Subtype.val v
 linarith

lemma injOn_capMap : InjOn (capMap j) (univ×ˢfiberDomain) := by
  have m {x}(p) (h : x ∈ fiberDomain) (u : x ∉ closedUnitDisk) :
      capMap j (p, x) ∉ range capGluing.j := by
    rcases h with h| ⟨a,rfl⟩
    · exact (u ((mem_closedUnitDisk x).mpr (mem_openDisk.mp h).le)).elim
    exact collar_outside_cap j u _
  rintro ⟨p, x⟩ hp ⟨q, y⟩ hq e
  by_cases v : x ∈ closedUnitDisk
  · rw [capMap_on_disk j ⟨_, v⟩] at e
    by_cases r : y ∈ closedUnitDisk
    · rw [capMap_on_disk j ⟨_, r⟩] at e
      exact congrArg (Prod.map (id (α := Manifold.TorusModel.Torus)) Subtype.val)
        (TubeEmbedding.component_injective j (capGluing.pushout.closed_right.injective e))
    exact (m q hq.2 r ⟨_, e⟩).elim
  by_cases r : y ∈ closedUnitDisk
  · rw [capMap_on_disk j ⟨_, r⟩] at e; exact (m p hp.2 v ⟨_, e.symm⟩).elim
  have a : x ∈ range thickness.inward :=
    hp.2.resolve_left (fun w => v ((mem_closedUnitDisk x).mpr (mem_openDisk.mp w).le))
  have b : y ∈ range thickness.inward :=
    hq.2.resolve_left (fun w => r ((mem_closedUnitDisk y).mpr (mem_openDisk.mp w).le))
  obtain ⟨⟨u, t⟩, rfl⟩ := a; obtain ⟨⟨w, d⟩, rfl⟩ := b
  rw [capMap_on_collar, capMap_on_collar] at e
  obtain ⟨e, (rfl : t = d)⟩ := Prod.mk.inj (capGluing.isOpenEmbedding_tube.injective e)
  obtain ⟨rfl, (rfl : u = w)⟩ := Prod.mk.inj (TubeEmbedding.component_injective j e)
  rfl

private def tubeCoords :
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

def chartDomain := tubeCoords ⁻¹' (univ ×ˢ fiberDomain)

def chartMap : TorusTube→CappedManifold := capMap j ∘ tubeCoords

lemma isOpen_chartDomain : IsOpen chartDomain :=
  tubeCoords.continuous.isOpen_preimage _ (isOpen_univ.prod isOpen_fiberDomain)

lemma localDiffeomorph_chartMap {x} (h : x ∈ chartDomain) :
 IsLocalDiffeomorphAt 𝓘(ℝ, TubeModel) (𝓡 4) ∞ (chartMap j) x := by

   let y := tubeCoords x
   let a : IsLocalDiffeomorphAt Manifold.TorusModel.I₄ Manifold.TorusModel.I₄ ∞ (capMap j) y :=
     (IsLocalDiffeomorphAt.comp _ _
      (show (torusAtlas.prod planeStructure).LocalDiffeoAt capGluing.atlas (capMap j) y from localDiffeomorph_capMap j (p := y.1) h.2) (capGluing.isLocalDiffeomorph_id (capMap j y)))
   exact (tubeCoords.isLocalDiffeomorph x).comp _ _ (a.comp _ _ (changeModel.isLocalDiffeomorph _))

def chart : Manifold.SmoothPartialEquiv TubeModel AmbientSpace TorusTube CappedManifold := by
 let Z := chartDomain
 have ji : InjOn (chartMap j) Z := fun _ a _ b k => tubeCoords.injective (injOn_capMap j a b k)
 let r := invFunOn (chartMap j) Z
 have d : InvOn r (chartMap j) Z (chartMap j '' Z) := ⟨ji.leftInvOn_invFunOn, by rintro _ ⟨x, k, rfl⟩;exact congrArg _ (ji.leftInvOn_invFunOn k)⟩
 refine {
   toFun := chartMap j
   invFun := r
   source := Z
   target := chartMap j '' Z
   open_source := isOpen_chartDomain
   open_target := ?_
   map_source' := mapsTo_image ..
   map_target' := fun y h => ?_
   left_inv' := d.1
   right_inv' := d.2
   contMDiffOn_toFun := fun _ h => (localDiffeomorph_chartMap j h).contMDiffAt.contMDiffWithinAt
   contMDiffOn_invFun := ?_ }
 all_goals try { obtain ⟨x, k, e⟩ := h; rw [← e, d.1 k];exact k}
 · apply isOpen_iff_mem_nhds.mpr; rintro _ ⟨x, k, rfl⟩
   let l := localDiffeomorph_chartMap j k
   filter_upwards [l.localInverse.open_source.mem_nhds l.localInverse_mem_source,
    l.localInverse_contMDiffAt.continuousAt (isOpen_chartDomain.mem_nhds
    (show l.localInverse (chartMap j x) ∈ chartDomain from
      by rw[l.localInverse_left_inv l.localInverse_mem_target]; exact k))] with y e t
   exact ⟨_, t, l.localInverse_right_inv e⟩
 · rintro _ ⟨x, k, rfl⟩
   let l := localDiffeomorph_chartMap j k
   apply ContMDiffAt.contMDiffWithinAt
   refine l.localInverse_contMDiffAt.congr_of_eventuallyEq ?_
   filter_upwards [l.localInverse.open_source.mem_nhds l.localInverse_mem_source,
    l.localInverse_contMDiffAt.continuousAt (isOpen_chartDomain.mem_nhds
    (show l.localInverse (chartMap j x) ∈ chartDomain from
      by rw[l.localInverse_left_inv l.localInverse_mem_target]; exact k))] with y e t
   exact (congrArg r (l.localInverse_right_inv e).symm).trans (d.1 t)

end CylinderOperators.CapTube

end

end OAI.Geometry.ExoticSphere

/-! **two** distinct normal directions on *both* charts. -/

namespace OAI.Geometry.ExoticSphere

open scoped ContDiff _root_.Topology _root_.Manifold Function
open Function Set Filter Manifold.PartialDiffeomorph _root_.Topology _root_.Manifold
open ExoticSphere Manifold.Gluing BoundaryFraming _root_.OAI.Geometry.ExoticSphere.Lattice Bars Manifold.TorusGluing
open Lattice.CollarWidth CapGluing ExoticSphere Manifold.Surface
open Cap
open Skein
open Skein.SeparatingCut hiding Band
noncomputable section
namespace CylinderOperators.Collar

open BoundaryFraming.AlternatingStrips BoundaryFraming.BoundaryCycles
open CapTube (chart)
open Incidence
open Skein.Isotopy.ParallelTori
open Skein.ChartIsotopy
open OAI.Geometry.ExoticSphere.SeamTori (corridorChart chartMap chartDomain)
open OAI.Geometry.ExoticSphere.SlotChart.Framing (sameSheet)

set_option maxRecDepth 8192
set_option synthInstance.maxSize 8192

variable {H : BallOperations} (o : Manifold.ChartOrientation AmbientSpace CappedManifold)
  (e : Reparametrization.PreservesIdentity H)

variable (r : CycleIndex) (z : Torus)

include o e

omit o e

abbrev centerAt (h : ℝ) := Manifold.SupportedIsotopy.axes.symm (h, (0 : ℝ))

end CylinderOperators.Collar

end

end OAI.Geometry.ExoticSphere

namespace OAI.Geometry.ExoticSphere

open scoped ContDiff _root_.Topology _root_.Manifold Function
open Function Set Filter Manifold.PartialDiffeomorph _root_.Topology _root_.Manifold
open ExoticSphere BoundaryFraming _root_.OAI.Geometry.ExoticSphere.Lattice Bars Manifold.TorusGluing
open Lattice.CollarWidth CapGluing ExoticSphere Manifold.Surface
open Cap
open Skein Skein.SeparatingCut
noncomputable section
namespace CylinderOperators.SlotPair

open BoundaryFraming.AlternatingStrips BoundaryFraming.BoundaryCycles
open CapTube (chart)
open Incidence
open Skein.Isotopy Skein.Isotopy.ParallelTori
open Skein.ChartIsotopy Skein.ChartIsotopy.TorusPair
open SeamTori
open Collar
set_option maxRecDepth 8192
set_option synthInstance.maxSize 8192

variable {H : BallOperations} (o : Manifold.ChartOrientation AmbientSpace CappedManifold)
  (e : Reparametrization.PreservesIdentity H)
local notation "S" => WesternCollar.cut o e

theorem combined_congr {c k : ParallelTori.TubeChart CappedManifold} (p : FramedPair c)
    (q : FramedPair k) (d : ∀i, (p.slice i).sheet = (q.slice i).sheet) :
    p.sheet = q.sheet := by
  have e : p.sheet.support=q.sheet.support := by rw [FramedPair.support_eq_iUnion, FramedPair.support_eq_iUnion]; exact iUnion_congr fun i=> congrArg (fun x : FramedSubmanifold AmbientSpace CappedManifold 2=>x.support) (d i)
  apply FramedSubmanifold.ext e; intro x a
  rw [FramedPair.support_eq_iUnion] at a; obtain ⟨i, t⟩ := mem_iUnion.mp a
  exact (FramedSubmanifold.union_frame (fun i => (p.slice i).sheet) _ _ t).trans
    ((congrArg (fun u : FramedSubmanifold AmbientSpace CappedManifold 2 => u.frame x) (d i)).trans
      (FramedSubmanifold.union_frame (fun j => (q.slice j).sheet) _ _ (i := i)
        (show x ∈ _ from d i ▸ t)).symm)

variable (r : CycleIndex)
local notation "C" => corridorChart (pieceAssignment.index r)
def IsCentered (p : FramedPair C) : Prop := ∀ i, (p.slice i).center 1 = 0

variable (p : FramedPair (corridorChart (pieceAssignment.index r))) (h : IsCentered r p)

variable {p r}
open RealInnerProductSpace

local notation "ft" => SeamTori.CorridorEnd
local notation "ℓ" => levels

def foot (s : Incidence.Slot) (i : Bool) : ft := (slotEquivCorridor s, i)

lemma mem_mark_iff (s : Incidence.Slot) (f : CorridorEnd) :
    f ∈ (TorusFactor.slot s).ends ↔ ∃ i, f = foot s i := by
  rw [TorusFactor.mem_ends]; constructor
  · intro v; exact ⟨f.isTarget, Prod.ext (slotEquivCorridor.symm.injective ((v : slotEquivCorridor.symm f.corridor = s).trans (slotEquivCorridor.symm_apply_apply s).symm)) rfl⟩
  rintro ⟨i, rfl⟩; exact slotEquivCorridor.symm_apply_apply s

def pair (s : Incidence.Slot) (h : ℓ) : FramedPair (corridorChart (slotEquivCorridor s)) where
 slice i := framedTorus (foot s i) h
 centers_ne e := by
   change Manifold.SupportedIsotopy.axes.symm ((h : ℝ), (- (1/2) : ℝ)) =
     Manifold.SupportedIsotopy.axes.symm ((h : ℝ), (1/2 : ℝ)) at e
   have a := congrArg Prod.snd (Manifold.SupportedIsotopy.axes.symm.injective e); norm_num at a

lemma opposite_signs (s) (h : ℓ) : OppositeSigns («S»:=S) (pair s h) := mul_neg_of_pos_of_neg (by change 0 < LinearMap.det (LinearMap.id (R:=ℝ) (M:=Euclidean 2)); simp) det_reflectNormal_neg

lemma height_eq (s i) (h : ℓ) : (pair s h|>.slice i).center 0 = (h : ℝ) :=
  Manifold.SupportedIsotopy.axes_symm_zero ..

lemma sheet_eq_pair (s) (h : ℓ) :
    torusUnion (TorusFactor.slot s).ends (fun _ => h) = (pair s h).sheet := by
 apply FramedSubmanifold.ext
 · ext x; rw [support_torusUnion, FramedPair.support_eq_iUnion]; constructor
   · intro p; obtain ⟨f, k, p⟩ := mem_iUnion₂.mp p
     obtain ⟨i, rfl⟩ := (mem_mark_iff s f).1 k; exact mem_iUnion.mpr ⟨i, p⟩
   intro p; obtain ⟨i, p⟩ := mem_iUnion.mp p; exact mem_iUnion₂.mpr ⟨foot s i, (mem_mark_iff ..).2 ⟨i, rfl⟩, p⟩
 intro x v; rw [support_torusUnion] at v; obtain ⟨f, k, p⟩ := mem_iUnion₂.mp v
 obtain ⟨i, rfl⟩ := (mem_mark_iff s f).1 k
 exact (frame_torusUnion (TorusFactor.slot s).ends (fun _ => h) k p).trans
   (FramedSubmanifold.union_frame (fun i => (framedTorus (foot s i) h).sheet) _ _ p).symm

end CylinderOperators.SlotPair

end

end OAI.Geometry.ExoticSphere

/-! Unlifted cylinder equalities do not in general give equalities of the classes we need. -/

namespace OAI.Geometry.ExoticSphere

open scoped ContDiff _root_.Topology _root_.Manifold Function Classical
open Function Set Filter Manifold.PartialDiffeomorph _root_.Topology _root_.Manifold
open ExoticSphere BoundaryFraming _root_.OAI.Geometry.ExoticSphere.Lattice Bars Manifold.TorusGluing
open Lattice.CollarWidth CapGluing ExoticSphere Manifold.Surface
open Cap
open Skein Skein.SeparatingCut
noncomputable section
namespace CylinderOperators.ReferenceLine

open BoundaryFraming.AlternatingStrips BoundaryFraming.BoundaryCycles
open OAI.Geometry.ExoticSphere.Incidence (Seam)
open Skein.Isotopy Skein.Isotopy.ParallelTori
open Skein.ChartIsotopy
open SeamTori
set_option maxRecDepth 8192
set_option synthInstance.maxSize 8192
open OAI.Geometry.ExoticSphere.Lattice.AttachingRegions (Slot)

local notation "stroke" => TorusFactor
local notation "Sₒ" => WesternCollar.cut
variable {H : BallOperations} (o : Manifold.ChartOrientation AmbientSpace CappedManifold)
  (e : Reparametrization.PreservesIdentity H)
local notation "S" => Sₒ o e

def AvoidsTube : stroke → AttachingRegions.Slot → Prop
  | .slot s, i => slotEquivCorridor s ≠ i
  | .seam s, i => sourceSeam i≠ s ∧ targetSeam i≠ s

lemma exists_common_unused_tube (a b : stroke) :
    ∃ i : AttachingRegions.Slot, AvoidsTube a i ∧ AvoidsTube b i := by
  have h (s t : Seam) (u v : AttachingRegions.Slot) :
     ∃ i:AttachingRegions.Slot, (sourceSeam i ≠ s ∧ targetSeam i ≠ s) ∧ (sourceSeam i≠t ∧ targetSeam i≠t) ∧ u≠i ∧ v≠i := by revert s t u v; decide +kernel
  cases a <;> cases b <;> rename_i u v
  · obtain ⟨i, x, y, _, _⟩ := h u v 0 0; exact ⟨i, x, y⟩
  · obtain ⟨i, x, _, t, _⟩ := h u u (slotEquivCorridor v) 0; exact ⟨i, x, t⟩
  · obtain ⟨i, x, _, t, _⟩ := h v v (slotEquivCorridor u) 0; exact ⟨i, t, x⟩
  obtain ⟨i, _, _, t, z⟩ := h 0 0 (slotEquivCorridor u) (slotEquivCorridor v); exact ⟨i, t, z⟩

lemma field_on_unused_tube {a : stroke} {j : AttachingRegions.Slot} (p : AvoidsTube a j) (z : Torus)
    (t : Manifold.Gluing.ClosedBand) :
    a.definingFunction (corridor j (z, t)) = (a.sign)*(1/2) := by
 cases a with
 | slot s =>
   unfold TorusFactor.definingFunction corridor; erw [(WestCorner.split West.attachment).pushout.lift_right]

   change (if slotEquivCorridor s=j then 1/2-|t.val| else -(1/2))= -1*(1/2); rw [ite_eq_right p]; ring
 | seam s =>
   unfold TorusFactor.definingFunction corridor; erw [(WestCorner.split West.attachment).pushout.lift_right]
   change (if s = sourceSeam j then min (1/2) (1/2+t.val) else if s = targetSeam j then min (1/2)
       (1/2-t.val) else 1/2) = 1*(1/2)
   rw [ite_eq_right (show s ≠ sourceSeam j from (And.left p).symm),
       ite_eq_right (show s ≠ targetSeam j from (And.right p).symm), one_mul]

lemma foot_ne_of_avoidsTube {a : stroke} {j : AttachingRegions.Slot} (p : AvoidsTube a j)
    {f : CorridorEnd} (h : f ∈ a.ends) :
    f.corridor ≠ j := by
  rw [TorusFactor.mem_ends] at h; cases a with
  | slot s=> exact ((show slotEquivCorridor s=f.corridor from (slotEquivCorridor.symm_apply_eq.mp (show slotEquivCorridor.symm f.corridor=s from h)).symm) ▸ p)
  | seam s=>
    intro w; subst j; change CorridorEnd.seam f = s at h; unfold CorridorEnd.seam at h; split at h; exact (And.right p) h; exact (And.left p) h

abbrev Level := Retiming.Height

variable (j : AttachingRegions.Slot)

abbrev basePoint (j : AttachingRegions.Slot) :=
  corridor j ((1, 1), Manifold.Gluing.ClosedBand.into 0)

abbrev line (j : AttachingRegions.Slot) (r : ℝ) := WesternCollar.collar (r, basePoint j)

def Normalized {a b : Boundary (S)} {x : PhasedBoundary a} {w : PhasedBoundary b}
    (F : PhasedFilling x w) :=
  ∀ r ∈ Icc a.time b.time, F.u (line j r) = 1

open Lattice.West
local instance : ConnectedSpace (WesternCollar.cut o e).Y := Boundary.connectedSpace

lemma normalized_glue {a b c : SeparatingCut.Boundary (S)} {x : PhasedBoundary a}
    {w : PhasedBoundary b} {z : PhasedBoundary c} {F : PhasedFilling w z} {G : PhasedFilling x w}
    (f : Normalized o e j F) (g : Normalized o e j G) (m : a.time ∈ levels) (n : c.time ∈ levels) :
      Normalized o e j (F.glue G) := by
  intro r h
  have j' : (S).height (line j r) = r :=
    WesternCollar.height_parametrize _ (levels_subset_collarInterval
        (show _ from ⟨lt_of_lt_of_le m.1 h.1, lt_of_le_of_lt h.2 n.2⟩))
  rcases le_total r b.time with l|l
  · erw [F.glue_right G (j'.symm ▸ l)]; exact g r ⟨h.1, l⟩
  erw [F.glue_left G (j'.symm ▸ l)]; exact f r ⟨l, h.2⟩

lemma normalized_factor (a : stroke) (J : Band) (h : Level) (p : h.val ∈ Ioo J.lo J.hi)
    (g : AvoidsTube a j) :
    Normalized o e j (a.filling p o e) := by
  intro r t; apply TorusFactor.phase_eq_one a p r _ (show _ from levels_subset_collarInterval (J.levels t))
  change (1 : ℝ)/4 ≤ a.sign*a.definingFunction (corridor _ (_, Manifold.Gluing.ClosedBand.into 0)); rw [field_on_unused_tube g, ← mul_assoc, a.sign_mul_self]; norm_num

lemma class_eq_of_rep_eq {a b : SeparatingCut.Boundary (S)} {x : PhasedBoundary a}
    {w : PhasedBoundary b} {F G : PhasedFilling x w}
    (p : Normalized o e j F) (q : Normalized o e j G) (m : a.time ∈ levels) (n : b.time ∈ levels)
    (t : F.rep.slots=[]) (c : F.rep = G.rep) : F.cls = G.cls := BoundaryLog.class_eq_of_eqOn_fiber
      (Retiming.Fixed.ambient_logs (WesternCollar.uses_sphere o e).logs) c t m n (basePoint j)
      (fun r h => (p r h).trans (q r h).symm)

def complement (l u : ℝ) : Set (S).X := (S).gap l u \ (line j '' Icc l u)

set_option backward.isDefEq.respectTransparency false in
lemma isOpen_complement {l u : ℝ} (p : l ∈ levels) (q : u ∈ levels) :
    IsOpen (complement o e j l u) :=
  (S).gap_open.sdiff
    (IsCompact.isClosed (isCompact_Icc.image_of_continuousOn (show ContinuousOn (line j)
            (Icc l u) from by
      intro x t; exact (((S).collar.continuousAt (x := (x, basePoint j)) (show (x, basePoint j) ∈ _ from (S).collar_source ▸ levels_subset_collarInterval (show _ from ⟨lt_of_lt_of_le p.1 t.1, lt_of_le_of_lt t.2 q.2⟩))).comp (f := fun r : ℝ => (r, basePoint j)) ((continuous_id.prodMk continuous_const).continuousAt (x := x))).continuousWithinAt)))

lemma mem_complement {l u : ℝ} {f : CorridorEnd} (p : f.corridor ≠ j) (w : Level)
    (s : w.val ∈ Ioo l u)
    (x : l ∈ levels) (z : u ∈ levels) : (framedTorus f w).sheet.support ⊆ complement o e j l u :=
      fun h t => by
 obtain ⟨a, rfl⟩ := (framedTorus f w).support_eq_range ▸ t
 refine ⟨(show WesternCollar.height _ ∈ Ioo l u from (height_of_mem_framedTorus f w _ t).symm ▸ s),
     ?_⟩
 rintro ⟨r, k, e₁⟩
 rw [framedTorus_apply] at e₁
 let S' := (S)
 exact p (corridor_injective (i := f.corridor) (j := j) (congrArg Prod.snd (S'.collar.injOn_source
   (S'.collar_source ▸ levels_subset_collarInterval (show w.val ∈ levels from w.prop))
   (S'.collar_source ▸ levels_subset_collarInterval (show r ∈ levels from ⟨lt_of_lt_of_le x.1 k.1, lt_of_le_of_lt k.2 z.2⟩)) e₁.symm))).1

theorem class_eq_of_pairMove {a b : SeparatingCut.Boundary (S)} {x : PhasedBoundary a}
    {w : PhasedBoundary b} {F G : PhasedFilling x w}
    (p : Normalized o e j F) (q : Normalized o e j G) (m : a.time ∈ levels) (n : b.time ∈ levels)
    (t : F.rep.slots=[]) (s : G.rep.slots=[]) (k : TorusPair.IsotopicIn
        (complement o e j a.time b.time) F.rep.sheet G.rep.sheet) : F.cls = G.cls := by
  obtain ⟨i, y, v⟩ := k; let g := i
  let u := y.mono sdiff_subset
  refine (PhasedFilling.cls_move F i u).trans (class_eq_of_rep_eq o e j ?_ q m n ?_
      (RelativeFilling.ext ?_ v))
  · intro r h
    change F.u (i.f.symm (line j r)) = 1; refine Eq.trans (congrArg F.u ?_) (p r h)
    exact y.within.symm.apply (x := line j r) (fun e => e.2 (mem_image_of_mem _ h))
  all_goals simp [s, t]

variable {I J : Type} (f : I→CorridorEnd) (r q : I→ Level)
variable {F : FramedSubmanifold AmbientSpace CappedManifold 2}

structure RepresentsFeet (f : I→CorridorEnd) (r : I→ Level)
    (F : FramedSubmanifold AmbientSpace CappedManifold 2) :
    Prop where
  support_eq : F.support=⋃i, (framedTorus (f i) (r i)).sheet.support
  frame_eq (i : I) (x : CappedManifold) (h : x ∈ (framedTorus (f i) (r i)).sheet.support) : F.frame x = (framedTorus (f i) (r i)).sheet.frame x

namespace RepresentsFeet
variable {f r q}

lemma support_subset {l u : ℝ} (h : RepresentsFeet f r F) (k : ∀ i, (r i).val ∈ Ioo l u) :
    F.support ⊆ (S).gap l u := by
  intro x t; rw [h.support_eq] at t; obtain ⟨i, g⟩ := mem_iUnion.mp t; exact (show WesternCollar.height x ∈ Ioo l u from (height_of_mem_framedTorus _ _ _ g).symm ▸ k i)

lemma of_insertion (d : stroke) (h : Level) :
    RepresentsFeet ((↑) : d.ends → CorridorEnd) (fun _ => h) (torusUnion d.ends fun _ => h) where
  support_eq:= by rw [support_torusUnion,iUnion_subtype]
  frame_eq i x p := frame_torusUnion d.ends (fun _ => h) i.prop p

end RepresentsFeet
namespace Motion
open SeamTori.TorusFactor.HeightMotion

private lemma isotopy (f : CorridorEnd) (p q : Level) :
    SmoothMotion (fun t => framedTorus f (interpolate p q t)) where
  smooth_center := by refine (Manifold.SupportedIsotopy.axes.symm.contDiff.comp ?_); exact ((smoothInterpolate_smooth ..).prodMk contDiff_const)
  smooth_frame := contDiff_const (c := (normalFrame f).toContinuousLinearMap)
  eq_start _ w := congrArg (framedTorus f) ((interpolate_eq_start p q _ w).trans (interpolate_eq_start p q _ le_rfl).symm)
  eq_end _ w := congrArg (framedTorus f) ((interpolate_eq_end p q _ w).trans (interpolate_eq_end p q _ le_rfl).symm)

private lemma interpolate_lt (v w a b : Level) (p : v < w) (q : a < b) (t : ℝ) :
    interpolate v a t < interpolate w b t := by
  let g := Real.smoothTransition; let y := Real.smoothTransition t; have k : 0 ≤ y := Real.smoothTransition.nonneg _; have l : y ≤ 1 := Real.smoothTransition.le_one _; change v.val < w.val at p; change a.val < b.val at q
  change v.val+y*(a.val-v.val) < w.val+y*(b.val-w.val)
  rcases eq_or_lt_of_le k with u|u; nlinarith; nlinarith [mul_nonneg (sub_nonneg.mpr l) (sub_nonneg.mpr p.le)]

variable (l u : ℝ) (w : l ∈ levels) (p : u ∈ levels)
  (h : ∀i, (f i).corridor ≠ j) (k : ∀ i, (r i).val ∈ Ioo l u) (g : ∀ i, (q i).val ∈ Ioo l u)

def PreservesOrder : Prop := Pairwise (fun x y => f x = f y →
    (r x < r y ∧ q x < q y) ∨ (r y < r x ∧ q y < q x))

private lemma disjoint_supports {f g : CorridorEnd} {x y : Level} :
    f ≠ g ∨ x ≠ y → Disjoint (framedTorus f x).sheet.support (framedTorus g y).sheet.support := by
  intro h; apply Set.disjoint_left.mpr; intro w a b
  have t := (height_of_mem_framedTorus f x _ a).symm.trans (height_of_mem_framedTorus g y _ b)
  have e : x = y := Subtype.ext t
  cases e
  exact Set.disjoint_left.mp (disjoint_framedTori (fun _ => x) (h.resolve_right (fun y => y rfl))) a
    b

include h k g w p
lemma exists_ambientMove [Fintype I] (s : PreservesOrder f r q) :
    ∃ m : PositiveDiffeomorph (S), m.IsotopicIn (complement o e j l u) ∧
    ∀ i, (framedTorus (f i) (r i)).sheet.pushforward m.chart = (framedTorus (f i) (q i)).sheet := by
  let P (i : I) (t : ℝ) := framedTorus (f i) (interpolate (r i) (q i) t)
  have x (i t) : (P i t).sheet.support ⊆ complement o e j l u :=
    mem_complement o e j (h i) _ (towards.mem (k i) (g i) (transition_mem t)) w p
  have d (t : ℝ) : Pairwise (Disjoint on fun i => (P i t).sheet.support) := by
    intro i j v; apply disjoint_supports; by_cases a : f i = f j
    · right; rcases s v a with h|h; exacts [(interpolate_lt (r i) (r j) _ _ h.1 h.2 t).ne,(interpolate_lt _ _ _ _ h.1 h.2 t).ne']
    exact .inl a
  obtain ⟨m,h,v⟩ := exists_isotopy_tori («S»:=S) (p:=P) (isOpen_complement o e j w p) (fun i=> isotopy ..) x d 0 1
  exact ⟨m, h, fun i => (by specialize v i; unfold P at v; rwa [interpolate_eq_start _ _ _ le_rfl, interpolate_eq_end _ _ _ le_rfl] at v)⟩

end Motion

lemma class_eq_of_preservesOrder [Fintype I] {a b : SeparatingCut.Boundary (S)}
    {x : PhasedBoundary a} {w : PhasedBoundary b} {F G : PhasedFilling x w} (p : Normalized o e j F)
    (q' : Normalized o e j G)
    (l : a.time ∈ levels) (u : b.time ∈ levels) (t : F.rep.slots=[]) (d : G.rep.slots=[])
    (h₁ : RepresentsFeet f r F.rep.sheet) (h₂ : RepresentsFeet f q G.rep.sheet)
    (x₁ : ∀i, (r i).val ∈ Ioo a.time b.time) (x₂ : ∀i, (q i).val ∈ Ioo a.time b.time)
    (k : ∀i, (f i).corridor ≠ j) (h : Motion.PreservesOrder f r q) : F.cls = G.cls := by
  obtain ⟨m, y, z⟩ := Motion.exists_ambientMove o e j f r q a.time b.time l u k x₁ x₂ h
  exact class_eq_of_pairMove o e j p q' l u t d ⟨m, y, TorusFactor.move_union m h₁.support_eq
      h₁.frame_eq h₂.support_eq h₂.frame_eq z⟩

end CylinderOperators.ReferenceLine

end

end OAI.Geometry.ExoticSphere

/-! ## All heights and all occurrences -/

namespace OAI.Geometry.ExoticSphere

open scoped ContDiff _root_.Topology _root_.Manifold Function Classical
open Function Set Filter Manifold.PartialDiffeomorph _root_.Topology _root_.Manifold
open ExoticSphere BoundaryFraming _root_.OAI.Geometry.ExoticSphere.Lattice Bars Manifold.TorusGluing
open Lattice.CollarWidth CapGluing ExoticSphere Manifold.Surface
open Cap
open Skein Skein.SeparatingCut
noncomputable section
namespace CylinderOperators.Insertion

open BoundaryFraming.AlternatingStrips BoundaryFraming.BoundaryCycles
open OAI.Geometry.ExoticSphere.Incidence (Seam)
open Skein.Isotopy Skein.Isotopy.ParallelTori
open Skein.ChartIsotopy
open SeamTori ReferenceLine
set_option maxRecDepth 8192
set_option synthInstance.maxSize 8192
open OAI.Geometry.ExoticSphere.Lattice.AttachingRegions (Slot)
open Skein.Retiming (PhasedLink)
local notation "stroke" => TorusFactor

variable {H : BallOperations} (o : Manifold.ChartOrientation AmbientSpace CappedManifold)
  (e : Reparametrization.PreservesIdentity H)
local notation "S" => WesternCollar.cut o e
local notation "D" => PhasedLink.empty S
local notation "occur" => ReferenceLine.RepresentsFeet

variable {l i u r q : Level}

abbrev CylinderFilling (l i : Level) := (PhasedFilling ((D).color l) ((D).color i))

def band {l i : Level} (p : l < i) : Band where
 lo := l.val; hi := i.val; lt := p; levels := fun _ h => ⟨lt_of_lt_of_le l.prop.1 h.1, lt_of_le_of_lt h.2 i.prop.2⟩

def atHeight (a : stroke) (r : Level) (p : l < r) (t : r < i) : CylinderFilling o e l i :=
 a.filling (J := band (p.trans t)) (show r.val ∈ Ioo _ _ from ⟨p, t⟩) o e

abbrev emptyCylinder {l i : Level} (p : l < i) : CylinderFilling o e l i := (band p).betweenVacuum S

variable (a b : stroke) (j : AttachingRegions.Slot)

lemma normalized_atHeight (p : l < r) (t : r < i) (h : AvoidsTube a j) :
    Normalized o e j (atHeight o e a r p t) :=
  normalized_factor o e j a _ _ _ h

lemma normalized_emptyCylinder (p : l < i) : Normalized o e j (emptyCylinder o e p) :=
  fun _ _ => rfl

lemma degree_atHeight (p : l < r) (t : r < i) (Q : GradingRule (S)) :
    Q.deg (atHeight o e a r p t).rep = 0 :=
  a.degree_filling ..

section blank

private lemma sheet_glue_empty_left {Ω : Ambient} {a b c : Boundary Ω} (F : RelativeFilling a b)
    (G : RelativeFilling b c) (v : G.sheet = emptySheet Ω) (p : F.sheet.support ⊆
      Ω.gap a.time b.time) :
    (G.glue F).sheet = F.sheet := by
 apply FramedSubmanifold.ext_frame; funext x
 rcases le_total (Ω.height x) b.time with s|s
 · exact G.glue_right F s
 exact (G.glue_left F s).trans ((show G.sheet.frame x = 0 from v.symm ▸ rfl).trans
     (F.sheet.frame_zero_off_support x (fun q => (p q).2.not_ge s)).symm)

private lemma sheet_glue_empty_right {Ω : Ambient} {a b c : Boundary Ω} (G : RelativeFilling b c)
    (F : RelativeFilling a b) (v : F.sheet = emptySheet Ω) (p : G.sheet.support ⊆
      Ω.gap b.time c.time) :
    (G.glue F).sheet = G.sheet := by
 apply FramedSubmanifold.ext_frame; funext x
 rcases le_total b.time (Ω.height x) with s|s
 · exact G.glue_left F s
 exact (G.glue_right F s).trans ((show F.sheet.frame x = 0 from v.symm ▸ rfl).trans
     (G.sheet.frame_zero_off_support x (fun q => (p q).1.not_ge s)).symm)

variable {a}

lemma rep_glue_empty_above {c : Boundary (S)} {g : PhasedBoundary c} {x : CylinderFilling o e l i}
    {G : PhasedFilling ((D).color i) g}
    (p : x.rep.sheet.support ⊆ (S).gap l i) (s : G.rep.sheet = emptySheet S) :
      (G.glue x).rep.sheet = x.rep.sheet := sheet_glue_empty_left x.rep G.rep s p

lemma rep_glue_empty_below {c : Boundary (S)} {g : PhasedBoundary c} {x : CylinderFilling o e l i}
    {F : PhasedFilling g ((D).color l)}
    (p : x.rep.sheet.support ⊆ (S).gap l i) (s : F.rep.sheet = emptySheet S) :
      (x.glue F).rep.sheet = x.rep.sheet := sheet_glue_empty_right x.rep F.rep s p

end blank

lemma representsFeet (p : l < r) (t : r < i) :
    occur ((↑) : a.ends → CorridorEnd) (fun _ => r) (atHeight o e a r p t).rep.sheet :=
  RepresentsFeet.of_insertion ..

lemma support_subset (p : l < r) (t : r < i) :
    (atHeight o e a r p t).rep.sheet.support ⊆ (S).gap l i :=
  (representsFeet o e a p t).support_subset o e (fun _ => ⟨p, t⟩)

variable (F : CylinderFilling o e l i) (w : F.rep.sheet = torusUnion a.ends fun _ => q)
  (h : F.rep.slots=[]) (bright : Normalized o e j F) (k : l < q) (m : q < i)

include w h bright k m

theorem class_eq_atHeight (p : l < r) (t : r < i) (g : AvoidsTube a j) :
    F.cls = (atHeight o e a r p t).cls := by
  exact ReferenceLine.class_eq_of_preservesOrder o e j ((↑) : a.ends → CorridorEnd) (fun _ => q)
    (fun _ => r) bright (normalized_atHeight o e a j p t g) l.prop i.prop h rfl
    (w ▸ RepresentsFeet.of_insertion ..) (representsFeet o e a p t) (fun _ => ⟨k, m⟩)
    (fun _ => ⟨p, t⟩) (fun i => foot_ne_of_avoidsTube g i.prop)
    (fun _ _ d x => (d (Subtype.ext x)).elim)

omit w h bright k m

theorem extend_upper (d : i < u) (h : AvoidsTube a j) (p : l < r) (t : r < i) (k : l < q)
    (w : q < u) :
 gluePhased (emptyCylinder o e d).cls (atHeight o e a r p t).cls = (atHeight o e a q k w).cls := by
  rw [gluePhased_cls]; exact class_eq_atHeight o e a j _ (rep_glue_empty_above o e (support_subset o e a p t) rfl) rfl (normalized_glue o e j (normalized_emptyCylinder o e j d) (normalized_atHeight o e a j p t h) l.prop u.prop) p (t.trans d) k w h

theorem extend_lower (d : l < i) (h : AvoidsTube a j) (p : i < r) (t : r < u) (k : l < q)
    (w : q < u) :
 gluePhased (atHeight o e a r p t).cls (emptyCylinder o e d).cls = (atHeight o e a q k w).cls := by
  rw [gluePhased_cls]; exact class_eq_atHeight o e a j _ (rep_glue_empty_below o e (support_subset o e a p t) rfl) rfl (normalized_glue o e j (normalized_atHeight o e a j p t h) (normalized_emptyCylinder o e j d) l.prop u.prop) (d.trans p) t k w h

theorem class_independent_height (p : l < r) (t : r < i) (s : l < q) (d : q < i) :
    (atHeight o e a r p t).cls = (atHeight o e a q s d).cls := by
 obtain ⟨j, h, u⟩ := exists_common_unused_tube a a
 exact class_eq_atHeight o e a j _ rfl rfl (normalized_atHeight o e a j p t h) p t s d u

end CylinderOperators.Insertion

end

end OAI.Geometry.ExoticSphere
