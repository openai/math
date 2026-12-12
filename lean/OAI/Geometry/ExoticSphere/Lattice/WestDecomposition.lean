import OAI.Geometry.ExoticSphere.Lattice.AttachingRegions
import OAI.Geometry.Manifold.Gluing.PartialGluing

/-!
Regroup the western boundary along the node tori of B and C. The pieces are the cusp over B and the
filled cusp over C, together with the vertical pieces and the cusp over A.
-/

/-! ## The `-Y'` page geometry -/

namespace OAI.Geometry.ExoticSphere.Lattice.WestDecomposition

open Set Metric Function _root_.Topology TopologicalSpace Filter _root_.Manifold Manifold.Gluing
  Manifold.Surface Manifold.Surface.RiemannSphere Manifold.PuncturedBundle
open Pants CollarWidth Manifold.Surface.Squaring DoubleCover PunctureCenters Manifold.TorusGluing
  HorizontalFace CircleProduct FaceDecomposition SolidTorus Surgery CableFilling BoundaryAssembly
open Sum (inl inr)
open Manifold.Gluing.BoundaryPairing (SmoothGluing reflDiffeo)
open AttachingRegions
open scoped ContDiff
noncomputable section
set_option synthInstance.maxSize 2048

-- First seam assembly `SpaceB` & `SpaceC`.

abbrev verticalPieces := FourthHoleFilling.filledBody.sum pair12

abbrev verticalCharts := (shearCharts height0).sum charts12

abbrev piecesB := region4.sum region6

abbrev piecesC := region5.sum region7

abbrev chartsB := (shearCharts height4).sum CableFilling.freeCharts

abbrev chartsC := (shearCharts height5).sum CableFilling.freeCharts

abbrev FreeIndex := Fin 3

abbrev freeBoundary := tori FreeIndex

def freeCharts : Parametrization freeBoundary FreeIndex := Parametrization.copies _

abbrev NodePort := Fin 3 ⊕ Fin 2

/-- `SpaceB` and `SpaceC` use one marked attaching face between their two sectors (the node). -/
def nodeMatching (f : FreeIndex → NodePort)
    (H : Bijective (Sum.elim (fun _ : Unit => inr (1 : Fin 2))
    (Sum.elim (fun _ : Unit => inl (2 : Fin 3)) f))) : Matching NodePort Unit FreeIndex where
  p := ComponentMap.reindex fun _ => inr 1
  q := ⟨fun _ => inl 2, fun _ => TorusMatrix.swap⟩
  freeRoute := ComponentMap.reindex f
  bijective := H

def matchingB : Matching NodePort Unit FreeIndex := nodeMatching ![inr 0, inl 0, inl 1] (by
  constructor
  · unfold Injective; decide
  unfold Surjective; decide)

def matchingC : Matching NodePort Unit FreeIndex := nodeMatching ![inl 0, inr 0, inl 1] (by
  constructor
  · unfold Injective; decide
  unfold Surjective; decide)

def nodeB := matchingB.gluing chartsB Parametrization.single WestDecomposition.freeCharts

def nodeC := matchingC.gluing chartsC Parametrization.single WestDecomposition.freeCharts

abbrev gluingB := nodeB.collars piecesB

abbrev gluingC := nodeC.collars piecesC

abbrev SpaceB := gluingB.embeddings.Glued

abbrev SpaceC := gluingC.embeddings.Glued

def bodyB : CollaredManifold SpaceB freeBoundary := nodeB.quotientManifold piecesB

def bodyC : CollaredManifold SpaceC freeBoundary := nodeC.quotientManifold piecesC

abbrev projectionB := gluingB.embeddings.projection

abbrev projectionC := gluingC.embeddings.projection

def quotientB : SmoothGluing piecesB nodeB bodyB projectionB := nodeB.quotientGluing piecesB

def quotientC : SmoothGluing piecesC nodeC bodyC projectionC := nodeC.quotientGluing piecesC

lemma realizes_nodeB :
    matchingB.Realizes chartsB Parametrization.single WestDecomposition.freeCharts nodeB :=
  Matching.realizes_gluing ..

lemma realizes_nodeC :
    matchingC.Realizes chartsC Parametrization.single WestDecomposition.freeCharts nodeC :=
  Matching.realizes_gluing ..

abbrev pieces := WestDecomposition.verticalPieces.sum (piecesB.sum piecesC)

abbrev pieceCharts := WestDecomposition.verticalCharts.sum (chartsB.sum chartsC)

abbrev nodePieces := WestDecomposition.verticalPieces.sum (bodyB.sum bodyC)

abbrev nodePieceCharts :=
  WestDecomposition.verticalCharts.sum (WestDecomposition.freeCharts.sum
      WestDecomposition.freeCharts)

abbrev VerticalPort := Fin 3 ⊕ PortPair 3

def nodes :=
  (BoundaryPairing.none ((boundary 3).sum ((boundary 3).sum (boundary 3)))).sum (nodeB.sum nodeC)

abbrev nodeCharts := Parametrization.empty.sum (Parametrization.single.sum Parametrization.single)

def nodesMatching := (Matching.empty VerticalPort).sum (matchingB.sum matchingC)

lemma realizes_nodes :
    nodesMatching.Realizes WestDecomposition.pieceCharts nodeCharts nodePieceCharts nodes :=
  (Matching.realizes_empty WestDecomposition.verticalCharts).sum (realizes_nodeB.sum realizes_nodeC)

abbrev PieceSpace :=
  (CircleProduct.Space FourthHoleFilling.pants ⊕ (CircleProduct.Space pants ⊕ CircleProduct.Space
        pants)) ⊕
    ((CircleProduct.Space CuspB.nodePants.pants ⊕ Cable6) ⊕
        (CircleProduct.Space CuspC.nodePants.pants ⊕ Cable7))

abbrev NodeSpace :=
  (CircleProduct.Space FourthHoleFilling.pants ⊕ (CircleProduct.Space pants ⊕ CircleProduct.Space
        pants)) ⊕ (SpaceB ⊕ SpaceC)

def nodeProjection : WestDecomposition.PieceSpace → NodeSpace :=
  Sum.map id (Sum.map projectionB projectionC)

def nodeQuotient : SmoothGluing WestDecomposition.pieces nodes nodePieces nodeProjection :=
  (BoundaryPairing.identityGluing WestDecomposition.verticalPieces).sum (quotientB.sum quotientC)

def routeB : ComponentMap FreeIndex (VerticalPort ⊕ FreeIndex ⊕ FreeIndex) :=
  ComponentMap.reindex ![inl (inl 1), inl (inr (inl B)), inl (inr (inr B))]

def routeC : ComponentMap FreeIndex (VerticalPort ⊕ FreeIndex ⊕ FreeIndex) :=
  ComponentMap.reindex ![inl (inl 2), inl (inr (inl C)), inl (inr (inr C))]

def freeRoute : ComponentMap FreeIndex (VerticalPort ⊕ FreeIndex ⊕ FreeIndex) :=
  ComponentMap.reindex ![inl (inl 0), inl (inr (inl A)), inl (inr (inr A))]

def faceMatching :
    Matching (VerticalPort ⊕ FreeIndex ⊕ FreeIndex) (FreeIndex⊕FreeIndex) FreeIndex := by
  refine ⟨routeB.elim routeC, { index := inr, matrix := fun _ => TorusMatrix.swap}, WestDecomposition.freeRoute, ?_⟩
  constructor
  · unfold Injective; decide
  unfold Surjective; decide

def faceGluing :=
  WestDecomposition.faceMatching.gluing nodePieceCharts
    (WestDecomposition.freeCharts.sum WestDecomposition.freeCharts) WestDecomposition.freeCharts

lemma realizes_faceGluing :
    WestDecomposition.faceMatching.Realizes nodePieceCharts
      (WestDecomposition.freeCharts.sum WestDecomposition.freeCharts) WestDecomposition.freeCharts
      faceGluing :=
  Matching.realizes_gluing ..

abbrev CutSpace := (WestDecomposition.faceGluing.collars nodePieces).embeddings.Glued

def cutBody : CollaredManifold WestDecomposition.CutSpace freeBoundary :=
  WestDecomposition.faceGluing.quotientManifold nodePieces

abbrev faceProjection := (WestDecomposition.faceGluing.collars nodePieces).embeddings.projection

def faceQuotient :
    SmoothGluing nodePieces WestDecomposition.faceGluing WestDecomposition.cutBody faceProjection :=
  WestDecomposition.faceGluing.quotientGluing nodePieces

abbrev cutGluing := nodes.thenPair WestDecomposition.faceGluing

abbrev cutProjection : WestDecomposition.PieceSpace → CutSpace := faceProjection ∘ nodeProjection

def cutQuotient :
    SmoothGluing WestDecomposition.pieces WestDecomposition.cutGluing WestDecomposition.cutBody
      cutProjection :=
  nodeQuotient.comp WestDecomposition.faceQuotient

def cutMatching := nodesMatching.extend WestDecomposition.faceMatching

abbrev cutCharts := nodeCharts.sum (WestDecomposition.freeCharts.sum WestDecomposition.freeCharts)

lemma realizes_cutGluing :
    WestDecomposition.cutMatching.Realizes WestDecomposition.pieceCharts WestDecomposition.cutCharts
      WestDecomposition.freeCharts cutGluing :=
  realizes_nodes.extend WestDecomposition.realizes_faceGluing

abbrev cutWithA := WestDecomposition.cutBody.sum region3

abbrev boundaryCharts := WestDecomposition.freeCharts.sum (shearCharts height3)
-- Glue exactly three slots back to seam 3.
def closingMatching : Matching (PortPair 3) (Fin 3) Empty := by
  refine ⟨ComponentMap.reindex inl, { index := inr, matrix := ![TorusMatrix.swap, TorusMatrix.midpointReflection, TorusMatrix.midpointReflection]}, ComponentMap.reindex Empty.elim, ?_⟩
  constructor
  · unfold Injective; decide
  unfold Surjective; decide

def closingGluing :=
  closingMatching.gluing boundaryCharts WestDecomposition.freeCharts Parametrization.empty

lemma realizes_closing :
    closingMatching.Realizes boundaryCharts WestDecomposition.freeCharts Parametrization.empty
      closingGluing :=
  Matching.realizes_gluing ..

abbrev allPieces := WestDecomposition.pieces.sum region3

abbrev gluing := (WestDecomposition.cutGluing.sum (BoundaryPairing.none _)).thenPair closingGluing

def matching := (WestDecomposition.cutMatching.sum (Matching.empty (Fin 3))).extend closingMatching

abbrev slotCharts :=
  (WestDecomposition.cutCharts.sum Parametrization.empty).sum WestDecomposition.freeCharts

lemma realizes_gluing :
    WestDecomposition.matching.Realizes (WestDecomposition.pieceCharts.sum (shearCharts height3))
      WestDecomposition.slotCharts Parametrization.empty gluing :=
  (realizes_cutGluing.sum (Matching.realizes_empty _)).extend realizes_closing

open Manifold.TorusGluing.MarkedEquiv in

def regroup :
    MarkedEquiv allPieces (WestDecomposition.pieceCharts.sum (shearCharts height3))
      AttachingRegions.body charts := by

  refine (swapLast.trans (swapLast.sum swapMiddle)).trans reassocRight

abbrev Slots := (((Empty⊕Unit⊕Unit) ⊕ (FreeIndex⊕FreeIndex)) ⊕ Empty) ⊕ FreeIndex

def slotMap : ComponentMap Slots Slot := ComponentMap.reindex (Sum.elim (Sum.elim
  (Sum.elim (Sum.elim Empty.elim (Sum.elim (fun _ => 9) (fun _ => 10)))
    (Sum.elim ![3, 4, 5] ![6, 7, 8])) Empty.elim) ![0, 1, 2])

lemma slotMap_bijective : Bijective slotMap.index := by
  constructor
  · unfold Injective; decide
  unfold Surjective; decide

set_option synthInstance.maxSize 4096 in
set_option maxRecDepth 8192 in
lemma compatible :
    WestDecomposition.matching.Compatible AttachingRegions.matching regroup.componentMap slotMap
      (ComponentMap.id Empty) := by
  decide

def slotEquiv :=
  WestDecomposition.slotCharts.diffeomorph AttachingRegions.slotCharts slotMap slotMap_bijective

lemma gluingEquiv :
    BoundaryPairing.Compatible WestDecomposition.gluing AttachingRegions.gluing
      regroup.boundaryEquiv slotEquiv (reflDiffeo _) :=
  WestDecomposition.realizes_gluing.transport_of_bijective AttachingRegions.realizes_gluing
    regroup.realizes (Parametrization.Realizes.id ..) slotMap_bijective compatible

variable {Y0 M X : Type} [TopologicalSpace Y0] {Z : SmoothStructure Y0 3}
  {S : CollarGluing vertical.collar horizontal.collar Y0}
 {D : S.Smooth Z} [TopologicalSpace M] [TopologicalSpace X] (F : HandleAttachment D M X)

def partialProjection :
    (WestDecomposition.PieceSpace ⊕ CircleProduct.Space CuspA.pants) →
      WestDecomposition.CutSpace ⊕ CircleProduct.Space CuspA.pants :=
  Sum.map WestDecomposition.cutProjection _root_.id

def partialQuotient :
    SmoothGluing allPieces (WestDecomposition.cutGluing.sum (BoundaryPairing.none _)) cutWithA
      partialProjection :=
  WestDecomposition.cutQuotient.sum (BoundaryPairing.identityGluing region3)

def quotient :
    SmoothGluing allPieces WestDecomposition.gluing (CollaredManifold.ofBoundaryless
        F.boundaryAtlas) (BoundaryGluing.projection F ∘ regroup.homeomorph) := by
  exact gluingEquiv.transfer regroup.preservesCollar (BoundaryGluing.quotient F)
    (CollaredManifold.PreservesCollar.refl _)

def closeCut : WestDecomposition.CutSpace ⊕ CircleProduct.Space CuspA.pants → X :=
  partialQuotient.factorMap (WestDecomposition.quotient F)

lemma closeCut_apply (z) :
    WestDecomposition.closeCut F (partialProjection z) = BoundaryGluing.projection F
      (regroup.homeomorph z) :=
  BoundaryPairing.SmoothGluing.factorMap_apply ..

def closingQuotient :
    SmoothGluing cutWithA closingGluing (CollaredManifold.ofBoundaryless F.boundaryAtlas)
      (WestDecomposition.closeCut F) :=
  partialQuotient.factorGluing (WestDecomposition.quotient F)

def slope : ComponentMap FreeIndex (Fin 3) :=
  ⟨_root_.id, ![TorusMatrix.swap, TorusMatrix.midpointReflection, TorusMatrix.midpointReflection]⟩

def boundaryEquiv :=
  WestDecomposition.freeCharts.diffeomorph (shearCharts height3) slope ⟨injective_id, surjective_id⟩

abbrev bodyA := region3.transfer boundaryEquiv.symm (Homeomorph.refl _)

lemma reunionEquiv :
    (BoundaryPairing.double freeBoundary).Compatible closingGluing (SmoothStructure.sumCongr _ _
        (Diffeomorph.refl ..) boundaryEquiv) (reflDiffeo _) (reflDiffeo _) := by
  apply (Matching.realizes_double WestDecomposition.freeCharts).transport realizes_closing
    ((Parametrization.Realizes.id WestDecomposition.freeCharts).sum
      (WestDecomposition.freeCharts.realizes_diffeomorph (shearCharts height3) slope ⟨injective_id,
          surjective_id⟩))
    (Parametrization.Realizes.id _) (Parametrization.Realizes.id _)
  decide

def reunionQuotient :
    SmoothGluing (WestDecomposition.cutBody.sum bodyA) (BoundaryPairing.double freeBoundary)
      (CollaredManifold.ofBoundaryless F.boundaryAtlas) (WestDecomposition.closeCut F) :=
  (show ((((Homeomorph.refl X)) ∘ WestDecomposition.closeCut F) ∘ (Homeomorph.sumCongr (Homeomorph.refl WestDecomposition.CutSpace) (Homeomorph.refl (CircleProduct.Space CuspA.pants)).symm)) = WestDecomposition.closeCut F from funext (fun x => by induction x <;> rfl)) ▸ (
  WestDecomposition.reunionEquiv.transfer ((CollaredManifold.PreservesCollar.refl _).sum (region3.transfer_preservesCollar boundaryEquiv.symm (Homeomorph.refl _)).symm)
    (closingQuotient F) (CollaredManifold.PreservesCollar.refl _))

def split : CollarGluing WestDecomposition.cutBody.collar bodyA.collar X :=
  BoundaryPairing.collarGluing (WestDecomposition.reunionQuotient F)

lemma split_atlas : (split F).Smooth F.boundaryAtlas := BoundaryPairing.collarGluing_smooth _

lemma split_left (x) :
    (split F).i (WestDecomposition.cutProjection x) = BoundaryGluing.projection F
      (regroup.homeomorph (inl x)) := by
  exact closeCut_apply F (inl x)

lemma split_right (x) : (split F).j x = BoundaryGluing.projection F (inl (inr x)) := by
  exact closeCut_apply F (inr x)

end

end OAI.Geometry.ExoticSphere.Lattice.WestDecomposition

namespace OAI.Geometry.ExoticSphere

namespace Lattice.WestDecomposition
open Set Metric Function _root_.Topology TopologicalSpace Filter _root_.Manifold Manifold.Gluing
  Manifold.Surface Manifold.Surface.RiemannSphere Manifold.PuncturedBundle
open Pants CollarWidth Manifold.Surface.Squaring DoubleCover PunctureCenters Manifold.TorusGluing
  HorizontalFace CircleProduct FaceDecomposition SolidTorus Surgery CableFilling BoundaryAssembly
open Sum (inl inr)
open Manifold.Gluing.BoundaryPairing (SmoothGluing reflDiffeo)
open AttachingRegions
open scoped ContDiff
noncomputable section
set_option synthInstance.maxSize 2048
open AttachingRegions.Unfilled
namespace IdentifyB

def fillingGluing := (emptyGluing.sum seam6)

def fillingMatching := ((unmarkedMatching height4).sum matching6)

def fillingCharts := (Parametrization.empty.sum Parametrization.single)

lemma realizes_filling :
    fillingMatching.Realizes CuspB.parametrization fillingCharts chartsB fillingGluing :=
  (realizes_empty height4).sum realizes_seam6

abbrev matching := fillingMatching.extend matchingB

abbrev gluing := fillingGluing.thenPair nodeB

abbrev seamCharts := fillingCharts.sum Parametrization.single

lemma realizes_gluing :
    IdentifyB.matching.Realizes CuspB.parametrization IdentifyB.seamCharts
      WestDecomposition.freeCharts gluing :=
  realizes_filling.extend realizes_nodeB

abbrev fill : CuspB.Pieces → CircleProduct.Space CuspB.nodePants.pants ⊕ Cable6 :=
  Sum.map id project6

def fillingQuotient : SmoothGluing CuspB.body fillingGluing piecesB fill :=
  (BoundaryPairing.identityGluing region4).sum CableFilling.quotient6

def quotient : SmoothGluing CuspB.body IdentifyB.gluing bodyB (projectionB ∘ fill) :=
  fillingQuotient.comp quotientB

abbrev Seam := (Empty⊕Unit)⊕Unit

def seamMap : ComponentMap IdentifyB.Seam (Fin 2) :=
  IdentifyB.matching.inducedMap CuspB.matching (ComponentMap.id _)
    (Sum.elim (Sum.elim Empty.elim (fun _ => 1)) (fun _ => 0)) (fun _ => true)

lemma seamMap_bijective : Bijective IdentifyB.seamMap.index := by
  constructor
  · unfold Injective; decide
  unfold Surjective; decide

def freeMap : ComponentMap FreeIndex (Fin 3) :=
  ⟨id, fun i => (CuspB.matching.freeRoute.matrix i)⁻¹ * IdentifyB.matching.freeRoute.matrix i⟩

lemma freeMap_bijective : Bijective freeMap.index := ⟨injective_id, surjective_id⟩

lemma compatible :
    IdentifyB.matching.Compatible CuspB.matching (ComponentMap.id _) IdentifyB.seamMap freeMap := by
  decide

def boundaryEquiv :=
  WestDecomposition.freeCharts.diffeomorph (Parametrization.copies _) freeMap freeMap_bijective

lemma gluingEquiv :
    IdentifyB.gluing.Compatible CuspB.gluing (reflDiffeo _) (IdentifyB.seamCharts.diffeomorph
        (Parametrization.copies _) IdentifyB.seamMap IdentifyB.seamMap_bijective) boundaryEquiv :=
  IdentifyB.realizes_gluing.transport_of_bijective (Matching.realizes_gluing CuspB.matching _ _
      WestDecomposition.freeCharts) (Parametrization.Realizes.id _)
    (WestDecomposition.freeCharts.realizes_diffeomorph ..) IdentifyB.seamMap_bijective
    IdentifyB.compatible

abbrev markedBody := portsB.body.transfer IdentifyB.boundaryEquiv.symm (Homeomorph.refl _)

def markedQuotient : SmoothGluing CuspB.body IdentifyB.gluing markedBody CuspB.projection :=
  IdentifyB.gluingEquiv.transfer (CollaredManifold.PreservesCollar.refl _) CuspB.quotient
    (portsB.body.transfer_preservesCollar IdentifyB.boundaryEquiv.symm _)

def homeomorph : SpaceB ≃ₜ region B := IdentifyB.quotient.homeomorph markedQuotient

lemma homeomorph_apply (x : CuspB.Pieces) :
    homeomorph (projectionB (fill x)) = CuspB.projection x :=
  IdentifyB.quotient.homeomorph_apply markedQuotient _

lemma marked_compatible : bodyB.PreservesCollar markedBody (reflDiffeo _) homeomorph :=
  IdentifyB.quotient.preservesCollar markedQuotient

lemma cusp_compatible : bodyB.PreservesCollar portsB.body IdentifyB.boundaryEquiv homeomorph :=
  marked_compatible.trans (portsB.body.transfer_preservesCollar IdentifyB.boundaryEquiv.symm
      (Homeomorph.refl _)).symm

end IdentifyB
end
end Lattice.WestDecomposition

namespace Lattice.WestDecomposition
open Set Metric Function _root_.Topology TopologicalSpace Filter _root_.Manifold Manifold.Gluing
  Manifold.Surface Manifold.Surface.RiemannSphere Manifold.PuncturedBundle
open Pants CollarWidth Manifold.Surface.Squaring DoubleCover PunctureCenters Manifold.TorusGluing
  HorizontalFace CircleProduct FaceDecomposition SolidTorus Surgery CableFilling BoundaryAssembly
open Sum (inl inr)
open Manifold.Gluing.BoundaryPairing (SmoothGluing reflDiffeo)
open AttachingRegions
open scoped ContDiff
noncomputable section
set_option synthInstance.maxSize 2048
open AttachingRegions.Unfilled
namespace IdentifyC

def fillingGluing := emptyGluing.sum seam7

def fillingMatching := (unmarkedMatching height5).sum matching7

def fillingCharts := Parametrization.empty.sum Parametrization.single

lemma realizes_filling :
    fillingMatching.Realizes ((CircleProduct.parametrization 3).sum
        ((CircleProduct.parametrization 3).sum Parametrization.single)) fillingCharts chartsC
      fillingGluing :=
  (realizes_empty height5).sum realizes_seam7

abbrev matching := fillingMatching.extend matchingC

abbrev gluing := fillingGluing.thenPair nodeC

abbrev seamCharts := fillingCharts.sum Parametrization.single

lemma realizes_gluing :
    IdentifyC.matching.Realizes ((CircleProduct.parametrization 3).sum
        ((CircleProduct.parametrization 3).sum Parametrization.single)) IdentifyC.seamCharts
      WestDecomposition.freeCharts gluing :=
  realizes_filling.extend realizes_nodeC

abbrev cablePieces := product7.sum solid

abbrev PieceSpace :=
  CircleProduct.Space CuspC.nodePants.pants ⊕ CircleProduct.Space CuspC.innerPants ⊕
    SolidTorus.Space

abbrev fillCable : IdentifyC.PieceSpace → CircleProduct.Space CuspC.nodePants.pants ⊕ Cable7 :=
  Sum.map id project7

def fillingQuotient : SmoothGluing (region5.sum cablePieces) fillingGluing piecesC fillCable :=
  (BoundaryPairing.identityGluing region5).sum quotient7

def quotient :
    SmoothGluing (region5.sum cablePieces) IdentifyC.gluing bodyC (projectionC ∘ fillCable) :=
  fillingQuotient.comp quotientC

abbrev FillingPort := Fin 4 ⊕ Unit

def cuspMatching : Matching FillingPort Unit FreeIndex := by
  refine ⟨⟨fun _ => inl 0, fun _ => fillingShear⟩, ComponentMap.reindex inr,
      ComponentMap.reindex ![inl 1, inl 2, inl 3], ?_⟩
  constructor
  · unfold Injective; decide
  unfold Surjective; decide

abbrev cuspCharts := (Parametrization.copies (Fin 4)).sum Parametrization.single

abbrev cuspWithSolid := portsC.body.sum solid

def cuspGluing :=
  IdentifyC.cuspMatching.gluing IdentifyC.cuspCharts Parametrization.single
    WestDecomposition.freeCharts

abbrev cuspIdentification := IdentifyC.cuspGluing.collars cuspWithSolid

abbrev Filled := cuspIdentification.embeddings.Glued

def filledBody : CollaredManifold Filled freeBoundary :=
  IdentifyC.cuspGluing.quotientManifold cuspWithSolid

abbrev fillCusp := cuspIdentification.embeddings.projection

def cuspQuotient : SmoothGluing cuspWithSolid IdentifyC.cuspGluing filledBody fillCusp :=
  IdentifyC.cuspGluing.quotientGluing cuspWithSolid

lemma realizes_cuspGluing :
    IdentifyC.cuspMatching.Realizes IdentifyC.cuspCharts Parametrization.single
      WestDecomposition.freeCharts cuspGluing :=
  Matching.realizes_gluing ..

def reorderedMatching := ((CuspC.matching.sum (Matching.empty Unit)).extend IdentifyC.cuspMatching)

def reorderedGluing := (CuspC.gluing.sum (BoundaryPairing.none _)).thenPair IdentifyC.cuspGluing

lemma realizes_reordered :
    reorderedMatching.Realizes (CuspC.parametrization.sum Parametrization.single)
      ((Parametrization.single.sum Parametrization.empty).sum Parametrization.single)
      WestDecomposition.freeCharts reorderedGluing :=
  ((Matching.realizes_gluing CuspC.matching CuspC.parametrization Parametrization.single
        (Parametrization.copies _)).sum (Matching.realizes_empty _)).extend
    IdentifyC.realizes_cuspGluing

def reorderedQuotient :
    SmoothGluing (CuspC.body.sum solid) reorderedGluing filledBody (fillCusp ∘
        Sum.map CuspC.projection id) :=
  (CuspC.quotient.sum (BoundaryPairing.identityGluing solid)).comp IdentifyC.cuspQuotient

open Manifold.TorusGluing.MarkedEquiv in
def regroup :
    MarkedEquiv (region5.sum cablePieces) ((CircleProduct.parametrization 3).sum
        ((CircleProduct.parametrization 3).sum Parametrization.single)) (CuspC.body.sum solid)
      (CuspC.parametrization.sum Parametrization.single) := reassocLeft

abbrev Seam := (Empty⊕Unit)⊕Unit

def seamMap : ComponentMap IdentifyC.Seam ((Unit ⊕ Empty) ⊕ Unit) :=
  IdentifyC.matching.inducedMap reorderedMatching IdentifyC.regroup.componentMap
  (Sum.elim (Sum.elim Empty.elim (fun _ => inr ())) (fun _ => inl (inl ()))) (fun _ => true)

lemma seamMap_bijective : Bijective IdentifyC.seamMap.index := by
  constructor
  · unfold Injective; decide
  unfold Surjective; decide

def freeMap : ComponentMap FreeIndex FreeIndex :=
  ⟨_root_.id, fun i => (reorderedMatching.freeRoute.matrix i)⁻¹ *
      IdentifyC.regroup.componentMap.matrix (IdentifyC.matching.freeRoute.index i) *
      IdentifyC.matching.freeRoute.matrix i⟩

lemma freeMap_bijective : Bijective freeMap.index := ⟨injective_id, surjective_id⟩

lemma compatible :
    IdentifyC.matching.Compatible reorderedMatching IdentifyC.regroup.componentMap IdentifyC.seamMap
      freeMap := by
  decide

def boundaryEquiv :=
  WestDecomposition.freeCharts.diffeomorph WestDecomposition.freeCharts freeMap freeMap_bijective

lemma gluingEquiv :
    IdentifyC.gluing.Compatible reorderedGluing IdentifyC.regroup.boundaryEquiv
      (IdentifyC.seamCharts.diffeomorph ((Parametrization.single.sum Parametrization.empty).sum
          Parametrization.single) IdentifyC.seamMap IdentifyC.seamMap_bijective) boundaryEquiv :=
  IdentifyC.realizes_gluing.transport_of_bijective realizes_reordered IdentifyC.regroup.realizes
    (WestDecomposition.freeCharts.realizes_diffeomorph ..) IdentifyC.seamMap_bijective
    IdentifyC.compatible

abbrev markedBody := filledBody.transfer IdentifyC.boundaryEquiv.symm (Homeomorph.refl _)

def markedQuotient :
    SmoothGluing (region5.sum cablePieces) IdentifyC.gluing markedBody
      ((fillCusp ∘ Sum.map CuspC.projection id) ∘ IdentifyC.regroup.homeomorph) :=
  IdentifyC.gluingEquiv.transfer IdentifyC.regroup.preservesCollar reorderedQuotient
    (filledBody.transfer_preservesCollar IdentifyC.boundaryEquiv.symm _)

def homeomorph : SpaceC ≃ₜ Filled := IdentifyC.quotient.homeomorph markedQuotient

lemma homeomorph_apply (x : IdentifyC.PieceSpace) :
    homeomorph (projectionC (fillCable x)) = fillCusp ((Sum.map CuspC.projection id)
        (IdentifyC.regroup.homeomorph x)) :=
  IdentifyC.quotient.homeomorph_apply markedQuotient _

lemma body_compatible : bodyC.PreservesCollar markedBody (reflDiffeo _) homeomorph :=
  IdentifyC.quotient.preservesCollar markedQuotient

lemma filled_compatible : bodyC.PreservesCollar filledBody IdentifyC.boundaryEquiv homeomorph :=
  body_compatible.trans (filledBody.transfer_preservesCollar IdentifyC.boundaryEquiv.symm
      (Homeomorph.refl _)).symm

end IdentifyC
end
end Lattice.WestDecomposition

end OAI.Geometry.ExoticSphere

namespace OAI.Geometry.ExoticSphere.Lattice.WestDecomposition.IdentifyC

open Set Filter _root_.Topology TopologicalSpace _root_.Manifold Manifold.Gluing Manifold.Surface
  Manifold.Surface.RiemannSphere Manifold.PuncturedBundle Manifold.Surface.Holomorphic
  Manifold.TorusGluing
open Manifold.Gluing.CollaredCylinder Manifold.Gluing.CollaredCylinder.Capping Pants CollarWidth
  Manifold.Surface.Squaring DoubleCover PunctureCenters HorizontalFace CircleProduct
  FaceDecomposition SolidTorus Surgery CableFilling
open Sum (inl inr)
open scoped ContDiff
open Manifold.Gluing.BoundaryPairing (SmoothGluing reflDiffeo)
open Function
noncomputable section
set_option synthInstance.maxSize 2048

def portMap : ComponentMap (FreeIndex ⊕ Unit) (Fin 4) :=
  (ComponentMap.reindex ![(1 : Fin 4), 2, 3]).elim ⟨fun _ => 0, fun _ => fillingShear⟩

lemma portMap_bijective : Bijective IdentifyC.portMap.index := by
 constructor
 · unfold Injective; decide
 unfold Surjective; decide

def allCharts := WestDecomposition.freeCharts.sum Parametrization.single

def portEquiv :=
  allCharts.diffeomorph (Parametrization.copies _) IdentifyC.portMap IdentifyC.portMap_bijective

lemma realizes_portEquiv :
    allCharts.Realizes (Parametrization.copies _) IdentifyC.portMap portEquiv :=
  allCharts.realizes_diffeomorph ..

abbrev markedCusp := portsC.body.transfer IdentifyC.portEquiv.symm (Homeomorph.refl _)

lemma marked_compatible :
    markedCusp.PreservesCollar portsC.body IdentifyC.portEquiv (Homeomorph.refl _) :=
  (portsC.body.transfer_preservesCollar ..).symm

abbrev solidWithCusp := solid.sum markedCusp

open Manifold.Gluing.Corner.PartialGluing

def cuspEquiv : MarkedEquiv markedCusp allCharts portsC.body (Parametrization.copies (Fin 4)) :=
  ⟨Homeomorph.refl _, IdentifyC.portEquiv, IdentifyC.portMap, marked_compatible,
      IdentifyC.realizes_portEquiv⟩

def swapEquiv :
    MarkedEquiv solidWithCusp (Parametrization.single.sum allCharts) cuspWithSolid cuspCharts :=
    ((MarkedEquiv.id solid Parametrization.single).sum cuspEquiv).trans (MarkedEquiv.swap ..)

def swapMatching : Matching (Unit⊕FreeIndex⊕Unit) Unit FreeIndex := by
 refine ⟨ComponentMap.reindex inl, ComponentMap.reindex (inr ∘ inr), ComponentMap.reindex
     (inr ∘ inl), ?_⟩
 constructor
 · unfold Injective; decide
 unfold Surjective; decide

lemma realizes_swap :
    swapMatching.Realizes (Parametrization.single.sum allCharts) Parametrization.single
      WestDecomposition.freeCharts (pairing freeBoundary smoothTorus) := by
 constructor <;> constructor
 · intro x y; change _ = inl _
   exact congrArg inl (congrArg (Parametrization.single.chart ()) (TorusMatrix.one_act y)).symm
 · intro x y; obtain rfl : x = () := rfl
   exact congrArg (inr ∘ inr ∘ Parametrization.single.chart ()) (TorusMatrix.one_act y).symm
 intro x y; exact congrArg (inr ∘ inl ∘ WestDecomposition.freeCharts.chart x) (TorusMatrix.one_act y).symm

lemma swap_compatible :
    swapMatching.Compatible cuspMatching swapEquiv.componentMap (ComponentMap.id Unit)
      (ComponentMap.id _) := by
  decide

lemma swapGluingEquiv :
    BoundaryPairing.Compatible (pairing freeBoundary smoothTorus) cuspGluing swapEquiv.boundaryEquiv
      (reflDiffeo _) (reflDiffeo _) :=
 realizes_swap.transport realizes_cuspGluing swapEquiv.realizes (Parametrization.Realizes.id _)
   (Parametrization.Realizes.id _) swap_compatible

abbrev swappedFill (x : SolidTorus.Space ⊕ region C) : Filled := fillCusp (Sum.swap x)

def swappedQuotient :
    SmoothGluing solidWithCusp (pairing freeBoundary smoothTorus) filledBody swappedFill := by
 convert swapGluingEquiv.transfer swapEquiv.preservesCollar cuspQuotient (CollaredManifold.PreservesCollar.refl _) using 1
 funext x; cases x <;> rfl

instance : T2Space (smoothTorus.X) := inferInstanceAs (T2Space Manifold.TorusModel.Torus)

instance : T2Space freeBoundary.X := inferInstanceAs (T2Space (FreeIndex×Manifold.TorusModel.Torus))

instance : CompactSpace freeBoundary.X :=
  inferInstanceAs (CompactSpace (FreeIndex×Manifold.TorusModel.Torus))

instance : T2Space Filled := cuspQuotient.model.hausdorff

instance : CompactSpace Filled := cuspQuotient.model.compact

namespace ProductFilling

abbrev sideCollar := ((Cylinder.manifold smoothTorus).sum (Cylinder.manifold freeBoundary)).collar

abbrev endCollar := (endManifold markedCusp).collar

abbrev Boundary := (sideCollar.span ProductFilling.endCollar).Pushout

def decomposition : CollarGluing sideCollar ProductFilling.endCollar Boundary :=
  CollarGluing.canonical _ _

def cutCorner :=
  partialCorner markedCusp decomposition decomposition.smooth_gluedAtlas Rounding.standard

abbrev attachment :=
  Capping.gluing markedCusp decomposition decomposition.smooth_gluedAtlas Rounding.standard solid
    swappedQuotient

abbrev side := (Cylinder.manifold freeBoundary)

abbrev ends := (filledBody.sum filledBody)

abbrev filledDecomposition := CollarGluing.canonical side ends

theorem exists_productEquiv :
    ∃ α : attachment.boundaryManifold.atlas.Diffeo
      (side.gluedAtlas ends filledDecomposition.pushout),
    attachment.gluedManifold.PreservesCollar (filledDecomposition.standardRounding
        (CollaredCylinder.corner filledBody)) α (Homeomorph.refl _) := by
  exact CollaredCylinder.Capping.exists_collaredEquiv ..

end ProductFilling
end

end OAI.Geometry.ExoticSphere.Lattice.WestDecomposition.IdentifyC
