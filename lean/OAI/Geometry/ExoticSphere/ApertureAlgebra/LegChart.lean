import OAI.Geometry.Skein.FramedTube.FiberContraction

/-!
The leg tube chart factors through the aperture chart by a change of torus coordinates and a planar
embedding.
-/

namespace OAI.Geometry.ExoticSphere

open scoped _root_.Manifold ContDiff _root_.Topology Function Cap
open Set Filter Function _root_.Topology Manifold.PartialDiffeomorph
open Skein Skein.SeparatingCut ParallelCore Skein.Sector
open Skein.AnnularTrace
open WesternCollar
open SlotChart

noncomputable section

namespace ApertureAlgebra.MarkedTube
open OAI.Geometry.Manifold.Surface.CollarWidth Skein.FramedTube.FiberContraction
open Skein.Sector.Region
variable (b : End)

variable {H : BallOperations} (u : Reparametrization.PreservesIdentity H)
  (k : SlotFraming.Incidence.Corridor)

open WesternCollar.Orientation (induced)

lemma legTube_chart (p : TorusTube) : (SlotFraming.Shear.tube k b).chart p = (chart k)
    ((endAction k b).act ((SlotFraming.Shear.correction k b).act p.1), nearLeg b p.2) :=
      SlotFraming.Shear.reparametrize_chart ..

end ApertureAlgebra.MarkedTube

end

end OAI.Geometry.ExoticSphere
