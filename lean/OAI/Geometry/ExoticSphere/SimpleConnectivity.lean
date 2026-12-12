import OAI.Geometry.ExoticSphere.MonodromyC

/-!
Boundary transport verifies the seam relations for the western fundamental group. The meridians
generate the fundamental group of the exterior and bound disks in the caps, so the capped manifold
is simply connected.
-/

namespace OAI.Geometry.ExoticSphere

namespace SimpleConnectivity
open Set Function Metric Filter _root_.Topology TopologicalSpace _root_.Manifold Manifold.Gluing
  Manifold.Surface Manifold.Surface.RiemannSphere Manifold.PuncturedBundle Manifold.TorusGluing
open _root_.OAI.Geometry.ExoticSphere.Lattice Lattice.CircleProduct Lattice.CableFilling Lattice.AttachingRegions Lattice.Pants
  Lattice.CollarWidth Lattice.HorizontalFace CableGluing
open Lattice.DoubleCover Lattice.PunctureCenters Manifold.Surface.Squaring PunctureHolonomy
  PunctureHolonomy.Pants PunctureHolonomy.RealPunctures WesternHolonomy WesternHolonomy.FiberPath
open OAI.AlgebraicTopology.GroupoidVanKampen OAI.AlgebraicTopology.GroupoidVanKampen.CollarGluing
  OAI.AlgebraicTopology.GroupoidVanKampen.Transport OAI.AlgebraicTopology.GroupoidVanKampen.ProductPaths
  Path.Homotopic.Quotient Bars Bars.Pairing Bars.Attachment
open scoped PathOrder unitInterval ContDiff
open TorusHolonomy hiding Slope torusLoop fiber_loop_conj
open MulAut (conj)
open WesternHolonomy.MonodromyC (fiberTransport cuspTransport baseHolonomy punctureHolonomy outerTransport)
open SeamRelations PeripheralRelations BarHolonomy.MatchRelations CapGluing BoundaryFraming
  WesternHolonomy.Generators WesternHolonomy.BoundaryTransport BarHolonomy BarHolonomy.Cable
noncomputable section
set_option synthInstance.maxSize 8192
variable {Y M Y' U V X : Type} [TopologicalSpace Y] {W : SmoothStructure Y 3}
  {S : Manifold.Gluing.CollarGluing Lattice.vertical.collar Lattice.horizontal.collar Y}
 {D : S.Smooth W} [TopologicalSpace M] [TopologicalSpace Y'] [TopologicalSpace U]
   [TopologicalSpace V] (F : Surgery.HandleAttachment D M Y')
 {G : Type*} [Group G] (T : AlgebraicTopology.GroupoidVanKampen.Transport M G)

abbrev puncturedTransport := Generators.puncturedTransport F T

abbrev baseTransport := basePathTransport (Generators.puncturedTransport F T)

lemma baseC_eq_conj :
    baseC F T = conj (SimpleConnectivity.baseTransport F T)
      (baseHolonomy (SimpleConnectivity.puncturedTransport F T)) := rfl

lemma fiberP_eq_conj :
    fiberP F T = conj (SimpleConnectivity.baseTransport F T) (RealPunctures.meridian
        (MonodromyC.fiberTransport (SimpleConnectivity.puncturedTransport F T)) 0) :=
  meridian_conj ..

lemma fiberQ_eq_conj :
    fiberQ F T = conj (SimpleConnectivity.baseTransport F T) (RealPunctures.meridian
        (MonodromyC.fiberTransport (SimpleConnectivity.puncturedTransport F T)) 1) :=
  meridian_conj ..

lemma fiberY_eq_conj :
    fiberY F T = conj (SimpleConnectivity.baseTransport F T) (RealPunctures.meridian
        (MonodromyC.fiberTransport (SimpleConnectivity.puncturedTransport F T)) 2) :=
  meridian_conj ..

open WesternHolonomy.MonodromyC (fiber7)

lemma fiberQ_inv_sq :
    (fiberQ F T ^ 2)⁻¹ = conj (SimpleConnectivity.baseTransport F T)
      (fiber7 (SimpleConnectivity.puncturedTransport F T)) := by
  rw [fiberQ_eq_conj, MonodromyC.fiber7_eq_inv_sq F T _ rfl, map_inv, map_pow]

lemma westernRelations :
    WesternRelations (fiberP F T) (fiberQ F T) (fiberY F T) (baseB F T) (baseC F T) where
  conj_b_inv_q := WesternHolonomy.MonodromyB.conjugate_Q (SimpleConnectivity.puncturedTransport F T)
  conj_b_inv_p := WesternHolonomy.MonodromyB.conjugate_P (SimpleConnectivity.puncturedTransport F T)
  commute_b_y := WesternHolonomy.MonodromyB.FixedPuncture.commute_Y (SimpleConnectivity.puncturedTransport F T)
  node := by rw [fiberQ_inv_sq,baseC_eq_conj,fiberQ_eq_conj,fiberY_eq_conj, ← map_mul,← map_mul,MonodromyC.node_product];
  commute_q_sq_inv_y := by rw [fiberQ_inv_sq,fiberY_eq_conj]; exact (MonodromyC.commute_Y (SimpleConnectivity.puncturedTransport F T)).map _
  commute_c_p := by rw [baseC_eq_conj,fiberP_eq_conj]; exact (MonodromyC.commute_P (SimpleConnectivity.puncturedTransport F T)).map _

lemma seam5_baseC :
    Represents ((BoundaryTransport.boundaryTransport F T).pull seam5) region5
      (AttachingRegions.shearCharts height5) 0 firstAxis (baseC F T) := by
  apply TorusHolonomy.Represents.of_gauge ((gauge5 F T).symm)
  apply Represents.of_point (y := MonodromyC.secondCircle negOne)
  change IsConj (baseC F T) (WesternHolonomy.MonodromyC.punctureHolonomy (SimpleConnectivity.puncturedTransport F T) _
      firstAxis)
  rw [baseC_eq_conj, MonodromyC.base_eq_left, ←GroupTheory.ParitySubgroup.conj_comp_apply]; exact (isConj_conj ..).symm

lemma seam5_fiberP :
    Represents ((BoundaryTransport.boundaryTransport F T).pull seam5) region5
      (AttachingRegions.shearCharts height5) 0 secondAxis (fiberP F T) := by
  apply TorusHolonomy.Represents.of_gauge ((gauge5 F T).symm)
  apply Represents.of_point (y := MonodromyC.secondCircle negOne)
  change IsConj (fiberP F T) (WesternHolonomy.MonodromyC.punctureHolonomy (SimpleConnectivity.puncturedTransport F T) _
      secondAxis)
  rw [fiberP_eq_conj, ← MonodromyC.meridian_P, ←GroupTheory.ParitySubgroup.conj_comp_apply]; exact (isConj_conj ..).symm

variable [PathConnectedSpace M]
variable (J : BarAttachment F U V)

lemma seamRelations : let T := transport F; WesternGenerators (BoundaryTransport.boundaryTransport F T) (fiberP F T) (fiberQ F T) (fiberY F T) (baseB F T) (baseC F T) := by
  dsimp only; let h := westernRelations F (transport F)
  exact ⟨h, WesternHolonomy.Generators.westernGenerators F h rfl rfl rfl rfl rfl, seam5_baseC ..,
      seam5_fiberP .., WesternHolonomy.MonodromyB.FixedPuncture.generators6 ..,
     MonodromyC.generators7 ..⟩

include F in
lemma trivial_vertex_images :
    ExteriorFundamentalGroup.TrivialVertexGroups J (Generators.basePoint F) :=
  WesternGenerators.vertexGroups_trivial F J _ (seamRelations F)

include F J
open ExteriorFundamentalGroup (meridian capBoundaryMap)

variable [TopologicalSpace X]

theorem simplyConnected_capped (K : Presentation J X) : SimplyConnectedSpace X :=
  ExteriorFundamentalGroup.simplyConnected_capped K (trivial_vertex_images F J)

end
end SimpleConnectivity

open _root_.OAI.Geometry.ExoticSphere.Lattice Lattice.West Bars.Exterior
noncomputable section
instance pathConnected_westernPiece : PathConnectedSpace West.Space :=
  CableGluing.pathConnected_westernPiece West.attachment
-- Exterior free on the marked basis.
open ExteriorFundamentalGroup (meridian capBoundaryMap)
open OAI.AlgebraicTopology.GroupoidVanKampen

instance simplyConnected_cappedManifold : SimplyConnectedSpace CappedManifold :=
  SimpleConnectivity.simplyConnected_capped West.attachment Bars.Exterior.attachment capGluing

end

end OAI.Geometry.ExoticSphere
