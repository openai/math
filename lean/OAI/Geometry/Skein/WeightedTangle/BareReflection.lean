import OAI.Geometry.Skein.WeightedTangle.CentralPotential
import OAI.Geometry.Skein.WeightedTangle.DiskComparison

/-!
A reflection of the underlying diagram induces reversal in the bare tangle theory.
-/

namespace OAI.Geometry.Skein.WeightedTangle

noncomputable section

set_option backward.isDefEq.respectTransparency false
open Manifold.Gluing Set Function Filter _root_.Topology PhasedTangle FramedFamily
open TangleCategory (Frame support pullFrame)
set_option genInjectivity false

variable {M N : Manifold.Collars.CollaredPiece 2} {P Q : Topology.Prism} {I : Type}
  {L : I → Manifold.Collars.CollaredPiece 2}

open SpatialAlgebra

variable {F : GlobalDiagram .bare}

def mirrorFlip (v : IsLocal F) (m : Mirror F) : (bareTheory v).Flip where
  map {_ s x y} := CategoryTheory.BigradedDG.Morita.CohomologyMap.ofMap ((m.flip s).map x y)

end

end OAI.Geometry.Skein.WeightedTangle
