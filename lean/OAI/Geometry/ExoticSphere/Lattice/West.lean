import OAI.Geometry.ExoticSphere.Lattice.WestDecomposition
import OAI.Geometry.Manifold.Cutting.ProperCut
import OAI.Geometry.Manifold.Gluing.InteriorCut

/-!
Attaching the surgery handle to the lattice defines the western body. Cutting this body into the
product over B and the filled product over C respects the collar germs.
-/

namespace OAI.Geometry.ExoticSphere.Lattice

open Set Filter Function Metric _root_.Manifold TopologicalSpace _root_.Topology Manifold.Gluing
  Manifold.Surface Manifold.Surface.RiemannSphere Manifold.PuncturedBundle
open Pants CollarWidth Manifold.Surface.Squaring DoubleCover PunctureCenters Manifold.TorusGluing
  HorizontalFace CircleProduct FaceDecomposition SolidTorus Surgery AttachingRegions
  AttachingRegions.Unfilled
open Sum (inl inr)
open Manifold.Gluing.BoundaryPairing (SmoothGluing)
open scoped ContDiff
noncomputable section
set_option synthInstance.maxSize 4096
local instance : CompactSpace Manifold.TorusModel.Torus := inferInstanceAs (CompactSpace (Circle × Circle))

namespace AttachingRegions

abbrev productEnds := (CircleProduct.boundary 3).sum (CircleProduct.boundary 3)

abbrev cableEnds := (tori (Fin 2)).sum (tori (Fin 2))

abbrev boundary := productEnds.sum (productEnds.sum (productEnds.sum cableEnds))

abbrev corridors := PairedCylinder.manifold AttachingRegions.gluing

instance : T2Space AttachingRegions.boundary.X :=
  (show (AttachingRegions.Port × Manifold.TorusModel.Torus) ≃ₜ
      AttachingRegions.boundary.X from AttachingRegions.charts.equiv.toHomeomorph).t2Space

local instance : CompactSpace AttachingRegions.Port := ⟨Set.finite_univ.isCompact⟩

instance : CompactSpace AttachingRegions.boundary.X :=
  (show (AttachingRegions.Port × Manifold.TorusModel.Torus) ≃ₜ
      AttachingRegions.boundary.X from AttachingRegions.charts.equiv.toHomeomorph).compactSpace

end AttachingRegions
namespace WestCorner

instance : T2Space (tori Slot).X := inferInstanceAs (T2Space (Slot × Manifold.TorusModel.Torus))

local instance : CompactSpace Slot := ⟨Set.finite_univ.isCompact⟩

instance : CompactSpace (tori Slot).X :=
  inferInstanceAs (CompactSpace (Slot × Manifold.TorusModel.Torus))

variable {Cold : Type} [TopologicalSpace Cold] {cold : SmoothStructure Cold 3}
  {S : CollarGluing vertical.collar horizontal.collar Cold} {stamp : S.Smooth cold}
  {O Y : Type} [TopologicalSpace O] [TopologicalSpace Y] (P : Surgery.HandleAttachment stamp O Y)

def split : CollarGluing AttachingRegions.body.collar corridors.collar Y :=
  PairedCylinder.gluing (AttachingRegions.BoundaryGluing.quotient P)

lemma compatibleAtlas : (split P).Smooth P.boundaryAtlas :=
  PairedCylinder.gluing_smooth (AttachingRegions.BoundaryGluing.quotient P)

def corner : Corner O AttachingRegions.body corridors :=
  (split P).splitCorner Rounding.standard P.body (compatibleAtlas P)

lemma attaching_boundary (x : Unfilled.FilledSpace) : (WestCorner.corner P).red.boundary x =
    P.body.collar.boundary (AttachingRegions.BoundaryGluing.projection P
        (AttachingRegions.gluing.pushIn AttachingRegions.body x)) :=
      CollarGluing.faceCollar_boundary ..

end WestCorner

namespace West

abbrev UnfilledBoundary := (vertical.collar.span horizontal.collar).Pushout

def decomposition : CollarGluing vertical.collar horizontal.collar UnfilledBoundary :=
  CollarGluing.canonical ..

def unfilledAtlas : SmoothStructure UnfilledBoundary 3 :=
  CollaredManifold.gluedAtlas vertical horizontal decomposition.pushout

lemma atlasCompatible : decomposition.Smooth unfilledAtlas := decomposition.smooth_gluedAtlas

abbrev Space := (((cutCorner atlasCompatible).red).span handleCorner.red).Pushout

abbrev Boundary := (cutBody.collar.span markedEnds.collar).Pushout

def attachment : HandleAttachment atlasCompatible West.Space Boundary :=
  CornerGluing.canonical (cutCorner atlasCompatible).toCornerCollars handleCorner.toCornerCollars

abbrev corner : Corner West.Space AttachingRegions.body corridors := WestCorner.corner attachment

end West
end

end OAI.Geometry.ExoticSphere.Lattice

namespace OAI.Geometry.ExoticSphere.Lattice.WestDecomposition.InsertedCylinder

open Set Metric Function Filter _root_.Topology TopologicalSpace _root_.Manifold Manifold.Gluing
  Manifold.Surface Manifold.Surface.RiemannSphere Manifold.PuncturedBundle
  Manifold.Surface.Holomorphic
open Sum (inl inr)
open Manifold.Gluing.CollarShift Pants CollarWidth Manifold.Surface.Squaring DoubleCover
  PunctureCenters Manifold.TorusGluing HorizontalFace CircleProduct FaceDecomposition SolidTorus
  Surgery CableFilling BoundaryAssembly
open Manifold.Gluing.BoundaryPairing (SmoothGluing reflDiffeo)
open scoped ContDiff
noncomputable section
set_option synthInstance.maxSize 2048
variable {Y : Type} [TopologicalSpace Y] {Z : SmoothStructure Y 3}
  {S : CollarGluing vertical.collar horizontal.collar Y} (D : S.Smooth Z)

def cutPort (x : Manifold.TorusModel.Torus) :=
  HorizontalFace.parametrization.chart (portsC.port 0) x

lemma closeCut_left (x : Manifold.TorusModel.Torus) (u : Half) :
    Surgery.closeCut D (Surgery.cutBody.collar.map (inl x, u)) = S.i (vertical.collar.map (cutPort x, u)) := by
  refine (congrArg (Surgery.closeCut D) (Surgery.cutQuotient.map_freeCollar (inl x, u))).trans ?_
  change Surgery.closeCut D (Surgery.cutProjection (BoundaryAssembly.pieces.collar.map (Surgery.cutGluing.free _, u))) = _
  rw [closeCut_project]
  erw [(Surgery.cutMatching.realizes_gluing BoundaryAssembly.pieceCharts remainingCharts Surgery.cutCharts).free.map_chart
      (inl ()) x]
  rw [free_left.1, free_left.2, TorusMatrix.one_act]
  let v := doublePort portPlus
  refine congrArg S.i ?_
  exact (vertical_compatible.map_collar _ _).trans (congrArg vertical.collar.map
      (Prod.ext ((realizes_verticalBoundaryEquiv.map_chart v x).trans
          (congrArg (HorizontalFace.parametrization.chart (portsC.port 0)) (TorusMatrix.one_act x)))
        rfl))

lemma closeCut_right (x : Manifold.TorusModel.Torus) (u : Half) :
    Surgery.closeCut D (Surgery.cutBody.collar.map (inr x, u)) = S.j (horizontal.collar.map (cutPort x, u)) := by
  refine (congrArg (Surgery.closeCut D) (Surgery.cutQuotient.map_freeCollar (inr x, u))).trans ?_
  change Surgery.closeCut D (Surgery.cutProjection (BoundaryAssembly.pieces.collar.map (Surgery.cutGluing.free _, u))) = _
  rw [closeCut_project]
  erw [(Surgery.cutMatching.realizes_gluing BoundaryAssembly.pieceCharts remainingCharts Surgery.cutCharts).free.map_chart
      (inr ()) x]
  rw [free_right.1, free_right.2]
  let p := cuspBodies.collar.map (FaceDecomposition.cuspCharts.chart (inr (inr 0)) x, u)
  refine congrArg S.j ?_
  have H : (CuspC.body.collar.map (CuspC.gluing.free (0, x), u)) =
        ((CuspC.body.collar.map (CuspC.parametrization.chart (inr 0) (CuspC.freeMatrix.act x), u))) := congrArg (fun w => CuspC.body.collar.map (w, u)) ((CuspC.matching.realizes_gluing _ _ _).free.map_chart 0 x)
  have K :
      CuspC.projection (CuspC.body.collar.map (CuspC.parametrization.chart (inr 0)
            (CuspC.freeMatrix.act x), u)) = portsC.body.collar.map ((0, x), u) :=
    (H ▸ CuspC.free_collar x u 0).symm

  change horizontalHomeomorph (inr (inr (CuspC.projection _))) = horizontal.collar.map _
  rw [K]; exact portsC.pullbackCollar.map_halfTube ..

lemma closeCut_bicollar (x : Manifold.TorusModel.Torus) (t : Band) :
    (reunion.collars Surgery.cutBody).tube (f := Surgery.closeCut D) (x, t) = S.tube (cutPort x, t) := by
  rcases Band.pos_or_neg t with ⟨u,rfl⟩|⟨u,rfl⟩
  exact ((reunion.collars Surgery.cutBody).pos (Surgery.reunionQuotient D).model (x, u)).trans
    ((closeCut_right D x u).trans (S.tube_pos ..).symm)
  exact ((reunion.collars Surgery.cutBody).neg (x, u)).trans ((closeCut_left D x u).trans
      (S.tube_neg ..).symm)

lemma cylinder_apply (x : Manifold.TorusModel.Torus) (v : ClosedBand) :
    Surgery.insertCylinder D (inr (x, v)) = S.tube (cutPort x, rescale v) :=
  closeCut_bicollar ..

lemma collar_left (x : Manifold.TorusModel.Torus) (u : Half) :
    Surgery.insertCylinder D (inl (Surgery.cutBody.collar.map (inl x, u))) =
      S.tube (cutPort x, Band.neg (shift u)) := by
  change Surgery.closeCut D _ = _
  erw [reunion.pushIn_paired Surgery.cutBody (inl x), closeCut_left D x (shift u)]
  exact (S.tube_neg ..).symm

lemma collar_right (x : Manifold.TorusModel.Torus) (u : Half) :
    Surgery.insertCylinder D (inl (Surgery.cutBody.collar.map (inr x, u))) =
      S.tube (cutPort x, Band.pos (shift u)) := by
  change Surgery.closeCut D _ = _
  erw [reunion.pushIn_paired Surgery.cutBody (inr x), closeCut_right D x (shift u)]
  exact (S.tube_pos ..).symm

lemma bicollar_left (x : Manifold.TorusModel.Torus) (t : Band) :
    (cutDecomposition D).tube (inl x, t) = S.tube (cutPort x, leftShift t) := by
  rcases Band.pos_or_neg t with ⟨u,rfl⟩|⟨u,rfl⟩
  erw [(cutDecomposition D).tube_pos, CollarShift.leftShift_pos]; exact cylinder_apply ..
  erw [(cutDecomposition D).tube_neg, CollarShift.leftShift_neg]; exact collar_left ..

lemma bicollar_right (x : Manifold.TorusModel.Torus) (t : Band) :
    (cutDecomposition D).tube (inr x, t) = S.tube (cutPort x, rightShift (Band.reflect t)) := by
  rcases Band.pos_or_neg t with ⟨u,rfl⟩|⟨u,rfl⟩
  erw [(cutDecomposition D).tube_pos, Rounding.Band.flip_pos, CollarShift.rightShift_neg]; exact cylinder_apply ..
  erw [(cutDecomposition D).tube_neg, Rounding.Band.flip_neg, CollarShift.rightShift_pos]; exact collar_right ..

end

end OAI.Geometry.ExoticSphere.Lattice.WestDecomposition.InsertedCylinder

namespace OAI.Geometry.ExoticSphere.Lattice.WestDecomposition.ProductComparison

open Set Filter _root_.Topology TopologicalSpace _root_.Manifold Manifold.Gluing Manifold.Surface
  Manifold.Surface.RiemannSphere Manifold.PuncturedBundle Manifold.TorusGluing
open Pants CollarWidth Manifold.Surface.Squaring DoubleCover PunctureCenters HorizontalFace
  CircleProduct FaceDecomposition SolidTorus Surgery CableFilling BoundaryAssembly
open IdentifyC IdentifyC.ProductFilling
open Manifold.Gluing.CollaredCylinder Manifold.Gluing.BoundaryPairing
open Sum (inl inr)
open scoped ContDiff
open Function Manifold.Gluing.CylinderContraction Manifold.Gluing.CollarShift
noncomputable section
set_option synthInstance.maxSize 2048

variable {Z N R : Type} [TopologicalSpace Z] [TopologicalSpace N]
 [TopologicalSpace R] [T2Space R]
variable {D : SmoothStructure Z 3} {K : CollaredManifold R cutBoundary}
  (old : CollarGluing torusCylinder.collar K.collar Z) (d : old.Smooth D)
  (Caller : CollaredManifold N (OpenManifold.mk Z D))

abbrev productBody :
    CollaredManifold (region C × ClosedBand) (OpenManifold.mk Boundary
        (CollaredManifold.gluedAtlas _ _ decomposition.pushout)) :=
  (decomposition.standardRounding (Capping.splitCylinder markedCusp))

abbrev cutDecomposition :
    CollarGluing torusCylinder.collar (Corner.PartialGluing.remainderManifold
        (Cylinder.manifold freeBoundary) (Capping.endManifold markedCusp)).collar Boundary :=
  Corner.PartialGluing.remainingCut decomposition decomposition.smooth_gluedAtlas

lemma compatibleAtlas :
    ProductComparison.cutDecomposition.Smooth (CollaredManifold.gluedAtlas _ _
        decomposition.pushout) :=
  Corner.PartialGluing.remainingCut_smooth ..

local notation "ℍ" => Boundary
local notation "Yθ" => (CollaredManifold.gluedAtlas _ _ decomposition.pushout)
variable [CompactSpace R]

structure CylinderIdentification where
  boundaryEquiv : (Yθ).Diffeo D
  homeomorph : (region C × ClosedBand) ≃ₜ N
  germ : productBody.PreservesCollarGerm Caller boundaryEquiv homeomorph
  cylinder_eq (x : Manifold.TorusModel.Torus) (w : ClosedBand) :
     boundaryEquiv (ProductComparison.cutDecomposition.tube (inl x, rescale (ClosedBand.neg w))) = old.i (fillingShear.act x, ClosedBand.neg w)
  right_germ : ∀ᶠ t in 𝓝 (0 : Band), ∀ x : Manifold.TorusModel.Torus, boundaryEquiv (ProductComparison.cutDecomposition.tube (inl x, rightShift t)) = old.tube (inr (fillingShear.act x), t)
  left_germ : ∀ᶠ t in 𝓝 (0 : Band), ∀ x : Manifold.TorusModel.Torus, boundaryEquiv (ProductComparison.cutDecomposition.tube (inl x, leftShift (Band.reflect t))) = old.tube (inl (fillingShear.act x), t)

instance : T2Space ℍ := by
  dsimp [Boundary]; infer_instance

instance : CompactSpace ℍ := by
  dsimp [Boundary]; infer_instance

variable (f : CylinderIdentification old Caller)

abbrev cutCorner := (old.splitCorner Rounding.standard Caller d)

abbrev boundarySwap := reverseBoundary fillingShear.diffeomorph

abbrev cylinderSwap := reverse fillingShear.diffeomorph

omit [T2Space R] [CompactSpace R] in
lemma map_cylinder :
    ∀ x : Cylinder.Space smoothTorus, adjustedBoundary ProductComparison.cutDecomposition
      compatibleAtlas f.boundaryEquiv (ProductComparison.cutDecomposition.i x) =
      old.i (cylinderSwap x) :=
  map_boundary ProductComparison.cutDecomposition compatibleAtlas fillingShear.diffeomorph old _
    f.cylinder_eq

omit [T2Space R] [CompactSpace R] in
lemma map_collar_germ :
    ∀ᶠ t : Band in 𝓝 0, ∀ x, adjustedBoundary ProductComparison.cutDecomposition compatibleAtlas
      f.boundaryEquiv (ProductComparison.cutDecomposition.tube (x, t)) =
      old.tube (ProductComparison.boundarySwap x, t) :=
  map_tube_germ ProductComparison.cutDecomposition compatibleAtlas fillingShear.diffeomorph old _
    f.right_germ f.left_germ

abbrev interpolatedMap :=
  adjustedBoundary ProductComparison.cutDecomposition compatibleAtlas f.boundaryEquiv

abbrev stretchedMap (r : OpenUnit) :=
  adjustedHomeomorph ProductComparison.cutDecomposition compatibleAtlas productBody
    (ψ := f.homeomorph) r

instance :
    CompactSpace (Corner.PartialGluing.Remainder (Cylinder.manifold freeBoundary)
        (Capping.endManifold markedCusp)) := by
  infer_instance

abbrev cutGerm :=
  CollarGluing.right_preservesGerm compatibleAtlas d
    (reverse_preservesCollar fillingShear.diffeomorph).preservesGerm (map_cylinder old Caller f)
    (map_collar_germ old Caller f)

omit [CompactSpace R] in
theorem cornerGerm (r : OpenUnit) :
    ProductFilling.cutCorner.PreservesFaceGerms (ProductComparison.cutCorner old d Caller)
      (reverse_preservesCollar fillingShear.diffeomorph).preservesGerm (cutGerm old d Caller f)
      (stretchedMap old Caller f r) :=
   adjusted_preservesFaceGerms ProductComparison.cutDecomposition compatibleAtlas
     fillingShear.diffeomorph old d productBody Caller f.boundaryEquiv f.cylinder_eq f.right_germ
     f.left_germ f.germ Rounding.standard Rounding.CornerMap.standard_flatAtAxes r

def swapEnds : SolidTorus.Space ⊕ SolidTorus.Space ≃ₜ EndSpace := Homeomorph.sumComm _ _

lemma ends_compatible :
    solidEnds.PreservesCollar markedEnds ProductComparison.boundarySwap swapEnds := by
  refine CollaredManifold.PreservesCollar.certify (g := Sum.swap) ?_ ?_ ?_
  · rintro (x|x) t
    exact (end_compatible.map_collar (inr x) t)
    exact (end_compatible.map_collar (inl x) t)
  · change ∀ z, markedEnds.inner.f (Sum.swap z) = _
    rintro (x|x) <;> rfl
  refine SmoothStructure.localDiffeo_of_sum _ _ _ ?_ ?_
  exact SmoothStructure.localDiffeo_inr _ _; exact SmoothStructure.localDiffeo_inl _ _

def reflectHandle : Handle ≃ₜ Handle := (Homeomorph.refl _).prodCongr ClosedBand.neg

lemma handleGerm :
    (CollaredCylinder.corner solid).PreservesFaceGerms handleCorner
      (reverse_preservesCollar fillingShear.diffeomorph).preservesGerm ends_compatible.preservesGerm
      reflectHandle := by
 refine ⟨Eventually.of_forall fun t x => ?_, Eventually.of_forall fun t x => ?_,
    SmoothStructure.prodCongr (reflDiffeo _) Manifold.Gluing.reflection, fun x => ?_⟩
 · obtain ⟨x, u⟩ := x
   exact (side_collar x (ClosedBand.neg u) t).symm
 · rcases x with x|x
   · exact (east_collar x t).symm
   change (x, ClosedBand.neg (ClosedBand.right t)) = handleCorner.blue.map (inl x, t); rw [west_collar]
   exact Prod.ext rfl (ClosedBand.neg.left_inv (ClosedBand.left t))
 · rfl

variable {B Cq : Type} [TopologicalSpace B] [TopologicalSpace Cq]
  (Pin : CornerGluing handleCorner.toCornerCollars (ProductComparison.cutCorner old d
        Caller).toCornerCollars B Cq)

def homeomorph (r : OpenUnit) : (Filled × ClosedBand) ≃ₜ B :=
   GlueMaps.homeomorph ProductFilling.attachment Pin handleGerm (cornerGerm old d Caller f r)

def attachmentEquiv (_r : OpenUnit) :=
  GlueMaps.boundaryDiffeo (k := ends_compatible.preservesGerm) (l := cutGerm old d Caller f)
    ProductFilling.attachment Pin

omit [CompactSpace R] in
lemma gluedGerm (r : OpenUnit) :
    CornerGluing.gluedManifold ProductFilling.attachment |>.PreservesCollarGerm
      (CornerGluing.gluedManifold Pin)
        (attachmentEquiv old d Caller f Pin r) (ProductComparison.homeomorph old d Caller f Pin
            r) :=
   GlueMaps.preservesGerm _ _ handleGerm (cornerGerm old d Caller f r)

omit [CompactSpace R] in
theorem exists_gluedGerm (r : OpenUnit) :
    ∃ (e : (side.gluedAtlas ends filledDecomposition.pushout).Diffeo Pin.boundaryManifold.atlas),
      (filledDecomposition.standardRounding (CollaredCylinder.corner
            filledBody)).PreservesCollarGerm (CornerGluing.gluedManifold Pin) e
        (ProductComparison.homeomorph old d Caller f Pin r) := by
  obtain ⟨α, A⟩ := ProductFilling.exists_productEquiv
  refine ⟨α.symm.trans (attachmentEquiv old d Caller f Pin r),
      ⟨?_, A.symm.preservesGerm.innerDiffeo.trans (gluedGerm old d Caller f Pin r).innerDiffeo, ?_⟩⟩
  · filter_upwards [(gluedGerm old d Caller f Pin r).map_collar_germ] with t h x
    exact (congrArg (ProductComparison.homeomorph old d Caller f Pin r)
        (A.symm.map_collar x t)).trans (h (α.symm x))
  intro x; exact ((gluedGerm old d Caller f Pin r).map_innerDiffeo _).trans (congrArg (ProductComparison.homeomorph old d Caller f Pin r) (A.symm.preservesGerm.map_innerDiffeo x))

omit [CompactSpace R] in

theorem homeomorph_right (r x) :
    ProductComparison.homeomorph old d Caller f Pin r (ProductFilling.attachment.j x) =
      Pin.j (stretchedMap old Caller f r x) :=
   GlueMaps.homeomorph_right _ _ _ _ _

omit [CompactSpace R] in
theorem homeomorph_left (r x) :
    ProductComparison.homeomorph old d Caller f Pin r (ProductFilling.attachment.i x) =
      Pin.i (reflectHandle x) :=
   GlueMaps.homeomorph_left _ _ _ _ _

end

end OAI.Geometry.ExoticSphere.Lattice.WestDecomposition.ProductComparison

namespace OAI.Geometry.ExoticSphere.Lattice.WestDecomposition.WestCut

open Set Function _root_.Topology TopologicalSpace Filter _root_.Manifold Manifold.Gluing
  Manifold.Surface Manifold.Surface.RiemannSphere Manifold.PuncturedBundle
open scoped ContDiff
open Pants CollarWidth Manifold.Surface.Squaring DoubleCover PunctureCenters Manifold.TorusGluing
  HorizontalFace CircleProduct FaceDecomposition SolidTorus Surgery CableFilling BoundaryAssembly
open _root_.OAI.Geometry.ExoticSphere.Lattice
open IdentifyC IdentifyC.ProductFilling
open Manifold.Gluing.CollaredCylinder Manifold.Gluing.BoundaryPairing Sum Manifold.Cutting
open Manifold.Gluing.CylinderContraction Manifold.Gluing.CollarShift Manifold.Gluing.Corner
  Manifold.Gluing.Corner.PartialGluing Manifold.Gluing.Corner.SuccessiveGluing
noncomputable section
set_option synthInstance.maxSize 2048

section helpers
variable {n : ℕ} {S : OpenManifold n} {X : Type} [TopologicalSpace X] [T2Space X]
variable (A : CollaredManifold X S) [CompactSpace X]

include A in
omit [T2Space X] in
protected theorem secondCountable : SecondCountableTopology X := by
  have : CompactSpace (A.collar.span A.collar).Pushout := inferInstance
  have : SecondCountableTopology (A.collar.span A.collar).Pushout :=
    (CollaredManifold.gluedAtlas _ _ ((A.collar.span A.collar).isPushout)).secondCountable
  exact (A.collar.span
      A.collar).isPushout.closed_left.isEmbedding.isInducing.secondCountableTopology

def compactBody : RegionOver S where
  X := X
  manifold := A
  secondCountable := WestCut.secondCountable A

def region : Region n := ⟨S, compactBody A⟩

omit [CompactSpace X] in
protected lemma transport_decomposition {Y Z : Type} [TopologicalSpace Y] [T2Space Y]
    [TopologicalSpace Z] {P : CollaredManifold X S} {Q : CollaredManifold Y S}
    [CompactSpace S.X] (C : CollarGluing P.collar Q.collar Z) {B : SmoothStructure Z (n+1)}
      (H : C.Smooth B)
    (Ω : Rounding.CornerMap) {W : Type} [TopologicalSpace W] (R : CollarGluing.WithBoundary W B) :
    (C.roundCorner Ω (C.splitCorner Ω R H) _ H).PreservesCollar R (reflDiffeo _)
      (Homeomorph.refl W) := by
  refine ⟨fun x t => ?_, Diffeomorph.refl .., fun x => rfl⟩
  change C.rounding Ω _ (x, t) = _
  obtain ⟨v,sE⟩|⟨v,sE⟩ := C.tiles_cover Ω (x,t)
  · exact (congrArg (C.rounding Ω (C.splitCorner Ω R H)) sE.symm).trans
      ((C.rounding_red ..).trans (congrArg _ sE))
  · exact (congrArg (C.rounding Ω (C.splitCorner Ω R H)) sE.symm).trans
      ((C.rounding_blue ..).trans (congrArg _ sE))

end helpers

variable {S : OpenManifold 2} [T2Space S.X] [CompactSpace S.X] (Page : Region 2) -- Needs same boundary type S, so use `RegionOver`.
variable {A : RegionOver S}
variable {T : RegionOver S} {Y0 : RegionOver ((Cylinder.boundary smoothTorus).sum S)}

variable {W Z N : Type} [TopologicalSpace W] [T2Space W] [CompactSpace W]
  [TopologicalSpace Z] [CompactSpace Z] [T2Space Z] [TopologicalSpace N]
  [T2Space N] [CompactSpace N]
variable {Q : RegionOver (S.sum cutBoundary)}
variable (K : Corner W (A.manifold.sum torusCylinder) Q.manifold)
            (TCap : Corner N A.manifold T.manifold)
variable (G : CollarGluing (A.manifold.sum torusCylinder).collar Q.manifold.collar Z)
  {I : SmoothStructure Z (2+1)} (D : G.Smooth I) [CompactSpace A.X] [CompactSpace T.X]
    [CompactSpace Q.X]

instance : CompactSpace (Cylinder.boundary smoothTorus).X :=
  inferInstanceAs (CompactSpace (Manifold.TorusModel.Torus⊕Manifold.TorusModel.Torus))

local notation "𝕍" => Rounding.standard
variable {O Y Ptr : Type} [TopologicalSpace O] [TopologicalSpace Y] [TopologicalSpace Ptr]
  [T2Space Y] [CompactSpace O] [CompactSpace Y] [T2Space O] (hinge : CornerGluing
      (firstCorner K G D 𝕍).toCornerCollars TCap.toCornerCollars O Y)

abbrev westBody := West.attachment.body

abbrev unfilledBoundary := SuccessiveGluing.remainingCut K G D 𝕍 hinge

structure UnfilledIdentification where
  boundaryEquiv : hinge.boundaryManifold.atlas.Diffeo West.unfilledAtlas
  homeomorph : O ≃ₜ Exterior
  germ : hinge.gluedManifold.PreservesCollarGerm (roundedBody West.atlasCompatible) boundaryEquiv homeomorph
  cylinder_eq (x) : boundaryEquiv ((unfilledBoundary K TCap G D hinge).i x) = Surgery.insertCylinder West.atlasCompatible (inr x)
  collar_germ : ∀ᶠ t : Band in 𝓝 0, ∀ x,
          boundaryEquiv ((unfilledBoundary K TCap G D hinge).tube (x, t)) = (cutDecomposition West.atlasCompatible).swap.tube (x, t)

open Manifold.Gluing.Corner.PartialGluing
open Manifold.Gluing.Corner.SuccessiveGluing

-- Both evaluation orders.
namespace Reattachment
open West

abbrev sideCollarB := (Cylinder.manifold (tori (Fin 3))).collar

abbrev endCollarB := (portsB.body.sum portsB.body).collar

abbrev BoundaryB := (sideCollarB.span endCollarB).Pushout

abbrev decompositionB : CollarGluing sideCollarB endCollarB BoundaryB := CollarGluing.canonical _ _

abbrev productB := decompositionB.standardRounding (CollaredCylinder.corner portsB.body)

-- ℓ-carrier arbitrary in λ-base.
variable {ZB : Type} [TopologicalSpace ZB] {Gb : SmoothStructure ZB 3}
  (far : CollarGluing A.manifold.collar T.manifold.collar ZB) (Δ : far.Smooth Gb)
-- Require the B section is geometrically recognized.
structure ProductIdentificationB where
  homeomorph : N ≃ₜ HorizontalFace.region B × ClosedBand
  boundaryEquiv : Gb.Diffeo (CollaredManifold.gluedAtlas _ _ decompositionB.pushout)
  germ : (far.roundCorner 𝕍 TCap Gb Δ).PreservesCollarGerm productB boundaryEquiv homeomorph

abbrev corner := (swapCorner K)

abbrev boundaryDecomposition := swappedCut G D

abbrev compatibleAtlas := swappedCut_smooth G D

abbrev roundedBody :=
  (boundaryDecomposition G D).roundCorner 𝕍 (Reattachment.corner K) _ (compatibleAtlas G D)

abbrev cylinderDecomposition :=
  (Corner.PartialGluing.remainingCut (boundaryDecomposition G D) (compatibleAtlas G D))

abbrev cutCorner := firstCorner (swapCorner K) (swappedCut G D) (swappedCut_smooth G D) 𝕍

abbrev CylinderIdentification :=
  ProductComparison.CylinderIdentification (cylinderDecomposition G D)
    (Reattachment.roundedBody K G D)

instance :
    CompactSpace (Corner.PartialGluing.Remainder A.manifold
        (SuccessiveGluing.swapBoundary Q.manifold)) :=
  inferInstanceAs _

variable (xp : CylinderIdentification K G D)

protected abbrev totalAttachment :=
  CornerGluing.canonical (SuccessiveGluing.secondCorner K G D 𝕍 hinge).toCornerCollars
    handleCorner.toCornerCollars

variable (L : UnfilledIdentification K TCap G D hinge)

abbrev cutGerm :=
  CollarGluing.right_preservesGerm (SuccessiveGluing.remainingCut_smooth K G D 𝕍 hinge)
    ((cutAtlas West.atlasCompatible).flip) ((CollaredManifold.PreservesCollar.refl
        torusCylinder).preservesGerm)
     (show ∀ x, L.boundaryEquiv ((SuccessiveGluing.remainingCut K G D 𝕍 hinge).i x) =
         (cutDecomposition West.atlasCompatible).swap.i
         ((Homeomorph.refl _) x) from fun x => L.cylinder_eq x) (show ∀ᶠ (t : Band) in 𝓝 0, ∀ x,
         L.boundaryEquiv ((SuccessiveGluing.remainingCut K G D 𝕍 hinge).tube (x, t)) =
         (cutDecomposition West.atlasCompatible).swap.tube ((reflDiffeo cutBoundary) x,
           t) from L.collar_germ)

omit [T2Space S.X] [T2Space W] [CompactSpace W] [CompactSpace Z] [T2Space Z] [T2Space N]
  [CompactSpace N] [CompactSpace A.X] [T2Space Y] [CompactSpace O] [CompactSpace Y] [T2Space O] in
theorem unfilledCornerGerm :
    (secondCorner K G D 𝕍 hinge).PreservesFaceGerms (Surgery.cutCorner West.atlasCompatible)
      (CollaredManifold.PreservesCollar.refl torusCylinder).preservesGerm
      (cutGerm K TCap G D hinge L) L.homeomorph :=
   CollarGluing.split_preservesGerms (SuccessiveGluing.remainingCut_smooth K G D 𝕍 hinge)
     ((cutAtlas West.atlasCompatible).flip)
     ((CollaredManifold.PreservesCollar.refl torusCylinder).preservesGerm)
     (show ∀ x, L.boundaryEquiv ((SuccessiveGluing.remainingCut K G D 𝕍 hinge).i x) =
         (cutDecomposition West.atlasCompatible).swap.i
         ((Homeomorph.refl _) x) from fun x => L.cylinder_eq x) (show ∀ᶠ (t : Band) in 𝓝 0, ∀ x,
         L.boundaryEquiv ((SuccessiveGluing.remainingCut K G D 𝕍 hinge).tube (x, t)) =
         (cutDecomposition West.atlasCompatible).swap.tube ((reflDiffeo cutBoundary) x,
           t) from L.collar_germ) 𝕍 Rounding.CornerMap.standard_flatAtAxes L.germ

private lemma handleGerm :
    handleCorner.PreservesFaceGerms handleCorner (CollaredManifold.PreservesCollar.refl
        torusCylinder).preservesGerm (CollaredManifold.PreservesCollar.refl
        markedEnds).preservesGerm (Homeomorph.refl _) :=
 ⟨Eventually.of_forall fun _ _ => rfl, Eventually.of_forall fun _ _ => rfl, Diffeomorph.refl ..,
     fun _ => rfl⟩

def attachmentHomeomorph :=
  GlueMaps.homeomorph (Reattachment.totalAttachment K TCap G D hinge) West.attachment
    (unfilledCornerGerm K TCap G D hinge L) handleGerm

omit [T2Space S.X] [T2Space W] [CompactSpace W] [CompactSpace Z] [T2Space Z] [T2Space N]
  [CompactSpace N] [CompactSpace A.X] [T2Space Y] [CompactSpace O] [CompactSpace Y] [T2Space O] in
lemma attachmentHomeomorph_germ :
    (Reattachment.totalAttachment K TCap G D hinge).gluedManifold.PreservesCollarGerm
      West.attachment.body
            (GlueMaps.boundaryDiffeo (Reattachment.totalAttachment K TCap G D hinge) West.attachment
                (k := cutGerm K TCap G D hinge L) (l :=
                  (CollaredManifold.PreservesCollar.refl markedEnds).preservesGerm))
            (attachmentHomeomorph K TCap G D hinge L) := GlueMaps.preservesGerm _ _ _ _

abbrev handleSpan := (Reattachment.cutCorner K G D).red.span handleCorner.red

abbrev handleAttachment :=
  CornerGluing.canonical (Reattachment.cutCorner K G D).toCornerCollars handleCorner.toCornerCollars

abbrev intermediateCorner :=
  secondCorner (swapCorner K) (swappedCut G D) _ 𝕍 (handleAttachment K G D)

abbrev finalAttachment :=
  CornerGluing.canonical (intermediateCorner K G D).toCornerCollars TCap.toCornerCollars

protected abbrev TotalSpace := ((intermediateCorner K G D).red.span TCap.red).Pushout

abbrev IntermediateSpace := (handleSpan K G D).Pushout

instance : T2Space (IntermediateSpace K G D) :=
  inferInstanceAs (T2Space ((handleSpan K G D).Pushout))

instance : CompactSpace (IntermediateSpace K G D) := (handleAttachment K G D).pushout.compact

abbrev intermediateBoundary :=
  SuccessiveGluing.remainingCut (swapCorner K) (swappedCut G D) (swappedCut_smooth G D) 𝕍
    (handleAttachment K G D)

abbrev intermediateAtlas :=
  SuccessiveGluing.remainingCut_smooth (swapCorner K) (swappedCut G D) (swappedCut_smooth G D) 𝕍
    (handleAttachment K G D)

abbrev intermediateBody :=
  intermediateBoundary K G D |>.roundCorner 𝕍 (intermediateCorner K G D)
    (handleAttachment K G D).boundaryManifold.atlas (intermediateAtlas K G D)

abbrev filledHomeomorph :=
  ProductComparison.homeomorph (cylinderDecomposition G D)
    (Corner.PartialGluing.remainingCut_smooth ..) (Reattachment.roundedBody K G D) xp
    ((handleAttachment K G D).swap)

private theorem germ_trans {n : ℕ} {X Y Z : Type}
    [TopologicalSpace X][TopologicalSpace Y][TopologicalSpace Z]
   {A B D : OpenManifold n} {X0 : CollaredManifold X A} {Y0 : CollaredManifold Y B}
     {Z0 : CollaredManifold Z D} {e : A.atlas.Diffeo B.atlas} {f : B.atlas.Diffeo D.atlas}
   {r : X≃ₜ Y} {s : Y≃ₜ Z} (j : X0.PreservesCollarGerm Y0 e r) (k : Y0.PreservesCollarGerm Z0 f s) :
   X0.PreservesCollarGerm Z0 (e.trans f) (r.trans s) := by
   refine ⟨?_, j.innerDiffeo.trans k.innerDiffeo, ?_⟩
   · filter_upwards [j.map_collar_germ, k.map_collar_germ] with t ht hu x; exact (congrArg s (ht x)).trans (hu (e x))
   intro x; exact (k.map_innerDiffeo _).trans (congrArg s (j.map_innerDiffeo x))

namespace Decomposition

omit [T2Space S.X] [T2Space W] [CompactSpace W] [CompactSpace Z] [T2Space Z] [CompactSpace Q.X] in
omit [CompactSpace A.X] in
theorem exists_productEquivC (r : OpenUnit) :
    ∃ e : (side.gluedAtlas ends filledDecomposition.pushout).Diffeo
      (handleAttachment K G D).boundaryManifold.atlas,
    (filledDecomposition.standardRounding (CollaredCylinder.corner filledBody)).PreservesCollarGerm
      (intermediateBody K G D) e (filledHomeomorph K G D xp r) := by
  obtain ⟨a, u⟩ :=
    ProductComparison.exists_gluedGerm (cylinderDecomposition G D)
      (Corner.PartialGluing.remainingCut_smooth ..) (Reattachment.roundedBody K G D) xp
      ((handleAttachment K G D).swap) r
  obtain ⟨p, _, i⟩ := (handleAttachment K G D).swap_preservesCollar
  have b :
      (intermediateBody K G D).PreservesCollar (handleAttachment K G D).gluedManifold (reflDiffeo _)
        (Homeomorph.refl _) :=
    WestCut.transport_decomposition (SuccessiveGluing.remainingCut (swapCorner K) (swappedCut G D) (swappedCut_smooth G D) 𝕍 (handleAttachment K G D)) (intermediateAtlas K G D) 𝕍 _
  refine ⟨(a.trans p).trans ((reflDiffeo _).symm), germ_trans (germ_trans u i.preservesGerm)
      b.symm.preservesGerm⟩

protected abbrev westHomeomorph : Reattachment.TotalSpace K TCap G D ≃ₜ West.Space :=
  (swapHomeomorph K G D 𝕍 hinge handleCorner (Reattachment.totalAttachment K TCap G D hinge)
      (handleAttachment K G D) (finalAttachment K TCap G D)).symm.trans
    (attachmentHomeomorph K TCap G D hinge L)

omit [T2Space S.X] [T2Space W] [CompactSpace W] [CompactSpace Z] [T2Space Z] [T2Space N]
  [CompactSpace N] [CompactSpace A.X] [T2Space Y] [CompactSpace O] [CompactSpace Y] [T2Space O] in
theorem exists_westEquiv :
    ∃ e : (finalAttachment K TCap G D).boundaryManifold.atlas.Diffeo
      West.attachment.boundaryManifold.atlas,
    (finalAttachment K TCap G D).gluedManifold.PreservesCollarGerm West.attachment.body e
      (Decomposition.westHomeomorph K TCap G D hinge L) := by
  obtain ⟨e, H⟩ :=
    Corner.SuccessiveGluing.swap_preservesCollar K G D 𝕍 hinge handleCorner
      (Reattachment.totalAttachment K TCap G D hinge) (handleAttachment K G D)
      (finalAttachment K TCap G D)
  exact ⟨_, germ_trans H.symm.preservesGerm (attachmentHomeomorph_germ K TCap G D hinge L) ⟩

variable (Uι : ProductIdentificationB TCap far Δ)

instance : CompactSpace (CapSpace markedEnds (SuccessiveGluing.swapBoundary Q.manifold)) := by
 infer_instance

protected abbrev interfaceBody :=
  compactBody (capManifold markedEnds (SuccessiveGluing.swapBoundary Q.manifold))

instance : SecondCountableTopology (IntermediateSpace K G D) :=
  WestCut.secondCountable (handleAttachment K G D).gluedManifold

private instance : SecondCountableTopology (Reattachment.TotalSpace K TCap G D) :=
  WestCut.secondCountable (finalAttachment K TCap G D).gluedManifold

instance : T2Space Lattice.West.Space :=
  inferInstanceAs (T2Space ((Surgery.cutCorner West.atlasCompatible).red.span
        handleCorner.red).Pushout)

abbrev cornerC (r : OpenUnit) :
    RoundedCorner (WestCut.region (filledDecomposition.standardRounding
          (CollaredCylinder.corner filledBody))) A (Decomposition.interfaceBody (Q := Q)) where
 M := IntermediateSpace K G D
 corner := intermediateCorner K G D
 boundary := (handleAttachment K G D).boundaryManifold
 gluing := intermediateBoundary K G D
 smooth := intermediateAtlas K G D
 rounding := 𝕍
 roundedEquiv := ⟨(filledHomeomorph K G D xp r).symm, _, (exists_productEquivC K G D xp r).choose_spec.symm⟩

abbrev cornerB : RoundedCorner (WestCut.region productB) A T where
 M := N
 secondCountable := WestCut.secondCountable (far.roundCorner 𝕍 TCap _ Δ)
 corner := TCap
 boundary := OpenManifold.mk ZB Gb
 gluing := far
 smooth := Δ
 rounding := 𝕍
 roundedEquiv := ⟨Uι.homeomorph, Uι.boundaryEquiv, Uι.germ⟩

protected def cut (r : OpenUnit) :
    ProperCut (WestCut.region (filledDecomposition.standardRounding
          (CollaredCylinder.corner filledBody))) (WestCut.region productB)
      (WestCut.region westBody) A (Decomposition.interfaceBody (Q := Q)) T where
 left := cornerC K G D xp r
 right := cornerB TCap far Δ Uι
 gluing := finalAttachment K TCap G D
 M := Reattachment.TotalSpace K TCap G D
 Z := _
 gluedEquiv := ⟨_, _, (exists_westEquiv K TCap G D hinge L).choose_spec⟩

omit [T2Space S.X] [CompactSpace Z] [T2Space Z] [CompactSpace A.X] [T2Space Y] [CompactSpace O]
  [CompactSpace Y] [T2Space O] in
lemma cut_C (r : OpenUnit) (x : W) :
   let CutZ := Decomposition.cut K TCap G D hinge far Δ xp L Uι r
   CutZ.gluedEquiv.homeomorph (CutZ.gluing.i ((handleAttachment K G D).i x)) =
     West.attachment.i (L.homeomorph (hinge.i x)) := by
  intro CutZ
  change attachmentHomeomorph K TCap G D hinge L ((swapHomeomorph K G D 𝕍 hinge handleCorner
        (Reattachment.totalAttachment K TCap G D hinge) (handleAttachment K G D)
        (finalAttachment K TCap G D)).symm ((finalAttachment K TCap G D).i
        ((handleAttachment K G D).i x))) = _
  have F :=
    (swap_base K G D 𝕍 hinge handleCorner (Reattachment.totalAttachment K TCap G D hinge)
        (handleAttachment K G D) (finalAttachment K TCap G D) x)
  rw [← F, Homeomorph.symm_apply_apply]; exact GlueMaps.homeomorph_left ..

omit [T2Space S.X] [CompactSpace Z] [T2Space Z] [CompactSpace A.X] [T2Space Y] [CompactSpace O]
  [CompactSpace Y] [T2Space O] in
lemma cut_handle (r : OpenUnit) (x : Handle) :
   let CutZ := Decomposition.cut K TCap G D hinge far Δ xp L Uι r
   CutZ.gluedEquiv.homeomorph (CutZ.gluing.i ((handleAttachment K G D).j x)) =
     West.attachment.j x := by
  intro CutZ
  change attachmentHomeomorph K TCap G D hinge L ((swapHomeomorph K G D 𝕍 hinge handleCorner
        (Reattachment.totalAttachment K TCap G D hinge) (handleAttachment K G D)
        (finalAttachment K TCap G D)).symm ((finalAttachment K TCap G D).i
        ((handleAttachment K G D).j x))) = _
  rw [← swap_right K G D 𝕍 hinge handleCorner (Reattachment.totalAttachment K TCap G D hinge) (handleAttachment K G D) (finalAttachment K TCap G D) x, Homeomorph.symm_apply_apply]; exact GlueMaps.homeomorph_right ..

omit [T2Space S.X] [CompactSpace Z] [T2Space Z] [CompactSpace A.X] [T2Space Y] [CompactSpace O]
  [CompactSpace Y] [T2Space O] in
lemma cut_B (r : OpenUnit) (x : N) :
   let CutZ := Decomposition.cut K TCap G D hinge far Δ xp L Uι r
   CutZ.gluedEquiv.homeomorph (CutZ.gluing.j x) = West.attachment.i (L.homeomorph (hinge.j x)) := by
  intro CutZ
  change attachmentHomeomorph K TCap G D hinge L ((swapHomeomorph K G D 𝕍 hinge handleCorner
        (Reattachment.totalAttachment K TCap G D hinge) (handleAttachment K G D)
        (finalAttachment K TCap G D)).symm ((finalAttachment K TCap G D).j x)) = _
  rw [← swap_left K G D 𝕍 hinge handleCorner (Reattachment.totalAttachment K TCap G D hinge) (handleAttachment K G D) (finalAttachment K TCap G D) x, Homeomorph.symm_apply_apply]; exact GlueMaps.homeomorph_left ..

end Decomposition

end Reattachment

end

end OAI.Geometry.ExoticSphere.Lattice.WestDecomposition.WestCut

namespace OAI.Geometry.ExoticSphere.Lattice.WestDecomposition.CutCollar

open Set Function Filter _root_.Topology TopologicalSpace _root_.Manifold Manifold.Gluing
  Manifold.Surface Manifold.Surface.RiemannSphere Manifold.PuncturedBundle
open scoped ContDiff
open Pants CollarWidth Manifold.Surface.Squaring DoubleCover PunctureCenters Manifold.TorusGluing
  HorizontalFace CircleProduct FaceDecomposition SolidTorus Surgery CableFilling BoundaryAssembly
open Manifold.Gluing.CollaredCylinder Manifold.Gluing.BoundaryPairing Sum Manifold.Gluing.Corner
  Manifold.Gluing.Rounding InsertedCylinder
noncomputable section
set_option synthInstance.maxSize 4096
variable {Y : Type} [TopologicalSpace Y] {Z : SmoothStructure Y 3}
  {S : CollarGluing vertical.collar horizontal.collar Y} (D : S.Smooth Z)

abbrev includeB (x : CuspB.Pieces) : BoundaryAssembly.PieceSpace := inr (inr (inl x))

abbrev includeC (x : CuspC.Pieces) : BoundaryAssembly.PieceSpace := inr (inr (inr x))

lemma collar_right (x : Manifold.TorusModel.Torus) (h : Half) :
    (Surgery.cutGluing.freeCollar BoundaryAssembly.pieces).map (inr x, h) =
    includeC ((CuspC.gluing.freeCollar CuspC.body).map ((0, x), h)) := by
 change BoundaryAssembly.pieces.collar.map (Surgery.cutGluing.free _, _) = _
 erw [(Surgery.cutMatching.realizes_gluing BoundaryAssembly.pieceCharts remainingCharts Surgery.cutCharts).free.map_chart (inr ()) x]
 rw [free_right.1, free_right.2]
 change _ = includeC (CuspC.body.collar.map (CuspC.gluing.free (0, x), h))
 erw [(CuspC.matching.realizes_gluing CuspC.parametrization Parametrization.single
       (Parametrization.copies _)).free.map_chart]
 rfl

lemma collar_left (x : Manifold.TorusModel.Torus) (h : Half) :
    ∃ y : VerticalSum, (Surgery.cutGluing.freeCollar BoundaryAssembly.pieces).map (inl x, h) = inl y := by
 change ∃ y, BoundaryAssembly.pieces.collar.map (Surgery.cutGluing.free _, _) = _
 erw [(Surgery.cutMatching.realizes_gluing BoundaryAssembly.pieceCharts remainingCharts Surgery.cutCharts).free.map_chart (inl ()) x]
 rw [free_left.1, free_left.2]
 exact ⟨_, rfl⟩

lemma projection_right (x : CuspC.Pieces) (s t) :
    Surgery.cutProjection (includeC x) = Surgery.cutBody.collar.map (inr s, t) ↔
      CuspC.projection x = portsC.body.collar.map ((0, s), t) := by
 erw [Surgery.cutQuotient.map_freeCollar, CutCollar.collar_right, CuspC.free_collar]
 constructor
 · intro h
   have U := Surgery.cutQuotient.model.injective_off_seam (Surgery.cutGluing.freeCollar_not_seams BoundaryAssembly.pieces (inr s, t)) (show Surgery.cutProjection ((Surgery.cutGluing.freeCollar BoundaryAssembly.pieces).map (inr s, t)) = Surgery.cutProjection (includeC x) from by erw [CutCollar.collar_right]; exact h.symm)
   erw [CutCollar.collar_right] at U
   exact congrArg CuspC.projection (Sum.inr_injective (Sum.inr_injective
         (Sum.inr_injective U.symm)))

 intro k
 have e0 :=
   (CuspC.quotient.model.injective_off_seam (CuspC.gluing.freeCollar_not_seams CuspC.body
         ((0, s), t)) k.symm)
 exact congrArg (Surgery.cutProjection ∘ includeC) e0.symm

local instance : T2Space (tori (Fin 4)).X := inferInstanceAs (T2Space ((Fin 4) × Manifold.TorusModel.Torus))

abbrev collarC : Collar Manifold.TorusModel.Torus (region C) :=
 restrictCollar (T := smoothTorus) portsC.body (fun x : Manifold.TorusModel.Torus => (0, x) : _ →
     (tori (Fin 4)).X) ((Parametrization.copies (Fin 4) |>.chart_openEmbedding
       (0 : Fin 4) |>.isEmbedding).continuous.isClosedEmbedding (Parametrization.copies
       (Fin 4) |>.chart_openEmbedding (0 : Fin 4) |>.injective))
   ((Parametrization.copies (Fin 4)).chart_local 0)

lemma mem_collarC (w : CuspC.Pieces) (h : Surgery.cutProjection (includeC w) ∈
      range (reunion.pairedCollar Surgery.cutBody).map) :
    ∃ s t, CuspC.projection w = portsC.body.collar.map ((0, s), t) := by
 rcases h with ⟨⟨s|s,t⟩,ht⟩
 ·

   have V0 :
       Surgery.cutProjection ((Surgery.cutGluing.freeCollar BoundaryAssembly.pieces).map ((inl s), t)) =
         Surgery.cutProjection (includeC w) :=
     (Surgery.cutQuotient.map_freeCollar (inl s, t)).symm.trans ht
   have O :=
     Surgery.cutQuotient.model.injective_off_seam (Surgery.cutGluing.freeCollar_not_seams BoundaryAssembly.pieces (inl s, t)) V0
   obtain ⟨y, Y⟩ := CutCollar.collar_left s t
   cases Y.symm.trans O
 exact ⟨s, t, (projection_right w s t).1 ht.symm⟩

lemma avoids_collar (w : CuspB.Pieces) :
    Surgery.cutProjection (includeB w) ∉ range (reunion.pairedCollar Surgery.cutBody).map := by
 rintro ⟨⟨s, t⟩, hr⟩
 have hr' : Surgery.cutBody.collar.map (s, t) = Surgery.cutProjection (includeB w) := by
     rcases s with s|s <;> exact hr
 have R : Surgery.cutProjection ((Surgery.cutGluing.freeCollar BoundaryAssembly.pieces).map (s, t)) = Surgery.cutProjection (includeB w) :=
   ((Surgery.cutQuotient.map_freeCollar (s, t)).symm).trans hr'
 have O := Surgery.cutQuotient.model.injective_off_seam (Surgery.cutGluing.freeCollar_not_seams BoundaryAssembly.pieces (s, t)) R
 rcases s with s|s
 · obtain ⟨y, e⟩ := CutCollar.collar_left s t
   cases e.symm.trans O
 erw [CutCollar.collar_right] at O; cases O

lemma boundary_B (w : CuspB.Pieces) :
   (cutCorner D).blue.boundary (Surgery.cutProjection (includeB w)) =
               Lattice.corner.blue.boundary (portsB.inclusion (CuspB.projection w)) := by
 rw [Surgery.free_boundary, show Surgery.insertCylinder D (inl (Surgery.cutProjection _)) =
     Surgery.closeCut D _ from congrArg (Surgery.closeCut D) ((reunion.pairedCollar Surgery.cutBody).reparam_off
       (avoids_collar w) CollarShift.shift), closeCut_project]
 change S.rounding Rounding.standard Lattice.corner (S.j _, _) = _
 rw[CollarGluing.rounding_right_zero]
 rfl

lemma boundary_C (w : CuspC.Pieces) :
  (cutCorner D).blue.boundary (Surgery.cutProjection (includeC w)) =
         Lattice.corner.blue.boundary (portsC.inclusion (collarC.pushIn (CuspC.projection w))) := by
 classical
 by_cases H : CuspC.projection w ∈ range collarC.map
 · obtain ⟨⟨s, t⟩, τ0⟩ := H; change portsC.body.collar.map ((0, s), t) = _ at τ0
   rw [Surgery.free_boundary, (projection_right w ..).2 τ0.symm, InsertedCylinder.collar_right]
   have p :
       collarC.pushIn (CuspC.projection w) = portsC.body.collar.map ((0, s),
           CollarShift.shift t) := by
     rw [← τ0]; exact collarC.pushIn_apply s t
   rw [p, S.tube_pos]
   have H :=
     S.rounding_right_zero Rounding.standard Lattice.corner (horizontal.collar.map (cutPort s,
           CollarShift.shift t))
   exact H.trans (congrArg Lattice.corner.blue.boundary (portsC.pullbackCollar.map_halfTube
         ((0, s), CollarShift.shift t)).symm)
 have R : Surgery.cutProjection (includeC w) ∉ range (reunion.pairedCollar Surgery.cutBody).map := fun h => by
   obtain ⟨s, t, h⟩ := mem_collarC w h; exact H ⟨(s, t), h.symm⟩
 have k : collarC.pushIn (CuspC.projection w) = CuspC.projection w := collarC.reparam_off H _
 rw [k, Surgery.free_boundary, show Surgery.insertCylinder D (inl (Surgery.cutProjection _)) =
     Surgery.closeCut D _ from congrArg (Surgery.closeCut D) ((reunion.pairedCollar Surgery.cutBody).reparam_off R
       CollarShift.shift), closeCut_project]
 exact S.rounding_right_zero Rounding.standard Lattice.corner _

end

end OAI.Geometry.ExoticSphere.Lattice.WestDecomposition.CutCollar
