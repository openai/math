import OAI.Geometry.ExoticSphere.ExteriorFundamentalGroup
import OAI.Geometry.Manifold.Surface.Punctures

/-!
Gluing solid tori to the boundary components of the cable pieces gives surjections on fundamental
groups. The collar decomposition also establishes path connectedness of the western piece.
-/

namespace OAI.Geometry.ExoticSphere.CableGluing

open Set Function Metric Filter _root_.Topology TopologicalSpace _root_.Manifold Manifold.Gluing
  Manifold.Surface Manifold.Surface.RiemannSphere Manifold.PuncturedBundle Manifold.TorusGluing
open _root_.OAI.Geometry.ExoticSphere.Lattice Lattice.CableFilling Lattice.AttachingRegions Bars Bars.Pairing Bars.Attachment
  BoundaryFraming Manifold.Gluing.PairedCylinder BoundaryFraming.AlternatingStrips
  BoundaryFraming.ArcCoordinates BoundaryFraming.BoundaryCycles CapGluing
open Lattice.CircleProduct Lattice.CollarWidth Lattice.SolidTorus
open Sum (inl inr)
open OAI.AlgebraicTopology.GroupoidVanKampen OAI.AlgebraicTopology.GroupoidVanKampen.CollarGluing
  OAI.AlgebraicTopology.GroupoidVanKampen.Transport OAI.AlgebraicTopology.GroupoidVanKampen.ProductPaths
  Path.Homotopic.Quotient
open scoped PathOrder ContDiff
noncomputable section
set_option synthInstance.maxSize 8192

namespace Framing
variable {A : OpenManifold 2} {X ι : Type} [TopologicalSpace ι] [DiscreteTopology ι]
  [TopologicalSpace X]
-- For any leg inclusion.

def torusCollar (P : CollaredManifold X A) (q : Parametrization A ι) (i : ι) (t : TorusMatrix) :
    Collar Manifold.TorusModel.Torus X :=
    BoundaryPairing.restrictCollar (T := smoothTorus) P (q.chart i ∘ t.act)
      ((q.chart_closedEmbedding i).comp t.diffeomorph.toHomeomorph.isClosedEmbedding)
      (SmoothStructure.LocalDiffeo.comp t.isLocalDiffeomorph (q.chart_local i))

end Framing

abbrev cable6Holes := CuspB.cableProfile.pants

abbrev cable6Collar := Framing.torusCollar product6 (parametrization 3) 1 CuspB.coneMatrix

abbrev cable7Collar := Framing.torusCollar product7 (parametrization 3) 0 slope7

lemma cable6_pushout :
    (cable6Collar.span solid.collar).IsPushout (project6 ∘ inl) (project6 ∘ inr) := by
  refine pushout_of_quotient quotient6.model (fun x => Or.inr ⟨?_, ?_⟩)
  · exact congrArg source6.collar.boundary (realizes_seam6.dest.map_chart () x).symm
  exact congrArg source6.collar.boundary ((realizes_seam6.src.map_chart () x).trans
      (congrArg (fun v : Manifold.TorusModel.Torus => inr (Parametrization.single.chart () v))
        (TorusMatrix.one_act x))).symm

lemma cable7_pushout :
    (cable7Collar.span solid.collar).IsPushout (project7 ∘ inl) (project7 ∘ inr) := by
  refine pushout_of_quotient quotient7.model (fun x => Or.inl ⟨?_, ?_⟩)
  exact congrArg source7.collar.boundary (realizes_seam7.src.map_chart () x).symm
  exact congrArg source7.collar.boundary ((realizes_seam7.dest.map_chart () x).trans
      (congrArg (fun v : Manifold.TorusModel.Torus => inr (Parametrization.single.chart () v))
        (TorusMatrix.one_act x))).symm

lemma solidTorus_surjective (x : Manifold.TorusModel.Torus) :
    SurjectiveOnLoops solid.collar.boundaryMap x := by
  have k :
      solid.collar.boundaryMap = product (ContinuousMap.id Circle)
        thickness.collaredDisk.collar.boundaryMap := rfl
  rw [k]; exact surjectiveOnLoops_prod _ _ (SurjectiveOnLoops.id _) (SurjectiveOnLoops.of_simplyConnected _ _)

def solidTorus_components : AttachmentComponents solid.collar.boundaryMap Unit Unit := by
  let _ : PathConnectedSpace smoothTorus.X :=
    inferInstanceAs (PathConnectedSpace Manifold.TorusModel.Torus)
  exact AttachmentComponents.single _ (1 : Manifold.TorusModel.Torus)

lemma cable7_surjective (x : CircleProduct.Space CuspC.innerPants) :
    SurjectiveOnLoops cable7_pushout.i' x :=
  Star.surjectiveOnLoops_tree _ solidTorus_components x fun _ => solidTorus_surjective _

instance : ContractibleSpace ↑ClosedBand :=
  (convex_Icc (-1 : ℝ) 1).contractibleSpace ⟨(0 : ℝ), by norm_num⟩

instance : ExteriorFundamentalGroup.ConnectedPieces where
 piece0 := inferInstanceAs (PathConnectedSpace (CircleProduct.Space FourthHoleFilling.pants))
 piece1 := inferInstanceAs (PathConnectedSpace (CircleProduct.Space Lattice.Pants.pants))
 piece3 := inferInstanceAs (PathConnectedSpace (CircleProduct.Space CuspA.pants))
 piece4 := inferInstanceAs (PathConnectedSpace (CircleProduct.Space CuspB.nodePants.pants))
 piece5 := inferInstanceAs (PathConnectedSpace (CircleProduct.Space CuspC.nodePants.pants))
 cable6 := Star.pathConnected cable6_pushout solidTorus_components
 cable7 := Star.pathConnected cable7_pushout solidTorus_components
 handleBar := inferInstanceAs (PathConnectedSpace ((Circle × Handle.puncturedTorus.complement) × ClosedBand))
 cableBar :=
    let _ : PathConnectedSpace Cable6 := Star.pathConnected cable6_pushout solidTorus_components
    inferInstanceAs (PathConnectedSpace (Cable6 × ClosedBand))

abbrev PantsSphereProduct := Lattice.Pants.pants.complement × RiemannSphere

def discNeighborhood : Topology.DiscNeighborhood CoveringSurface PantsSphereProduct chartRadius :=
  ⟨CollarWidth.diskWidth.one_lt, diskFamily.embedding, diskFamily.openEmbedding⟩

instance : PathConnectedSpace diskFamily.exterior := discNeighborhood.pathConnected_exterior

variable {Y M Y' W K X : Type} [TopologicalSpace Y] {Z : SmoothStructure Y 3}
  {S : Manifold.Gluing.CollarGluing vertical.collar horizontal.collar Y}
 {D : S.Smooth Z} [TopologicalSpace M] [TopologicalSpace Y'] {P : Surgery.HandleAttachment D M Y'}
 [TopologicalSpace W] [TopologicalSpace K] [TopologicalSpace X]

def slabComponents : AttachmentComponents Surgery.handleCorner.red.boundaryMap Unit Unit := by
  let _ : PathConnectedSpace (Cylinder.Space smoothTorus) :=
    inferInstanceAs (PathConnectedSpace (Manifold.TorusModel.Torus × ClosedBand))
  exact AttachmentComponents.single _ ((1 : Manifold.TorusModel.Torus), ClosedBand.left 0)

variable (P) in
include P in
lemma pathConnected_westernPiece : PathConnectedSpace M :=
  Star.pathConnected P.pushout slabComponents

lemma slab_surjective (x : Cylinder.Space smoothTorus) :
    SurjectiveOnLoops Surgery.handleCorner.red.boundaryMap x := by
  let g := Surgery.fillingShear.diffeomorph.toHomeomorph.prodCongr (Homeomorph.refl ↑ClosedBand)
  let q : C(Manifold.TorusModel.Torus × ClosedBand, Manifold.TorusModel.Torus × ClosedBand) :=
    homeoMap g.symm
  let a := product solid.collar.boundaryMap (ContinuousMap.id (ClosedBand : Type))
  have l : Surgery.handleCorner.red.boundaryMap = a.comp q := ContinuousMap.ext (fun u => by
    obtain ⟨p, h⟩ := g.surjective u; subst u; exact (Surgery.side_collar p.1 p.2 0).trans (congrArg a (g.symm_apply_apply p)).symm)
  rw [l]; apply (SurjectiveOnLoops.homeomorph g.symm (show _ from x)).comp
  exact surjectiveOnLoops_prod _ _ (solidTorus_surjective _) (SurjectiveOnLoops.id _)

variable (P)

lemma westernPiece_surjective (x : diskFamily.exterior) : SurjectiveOnLoops P.pushout.i' x :=
  Star.surjectiveOnLoops_tree P.pushout slabComponents x fun _ => slab_surjective _

end

end OAI.Geometry.ExoticSphere.CableGluing
