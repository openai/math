import OAI.Geometry.ExoticSphere.MeridianTrace.CupCap
import OAI.Geometry.Skein.SignedDisk.Sectors

/-!
The through diagram and the cup-cap generate the signed two-point sector used for the first jet.
-/

namespace OAI.Geometry.ExoticSphere

noncomputable section

set_option genInjectivity false
namespace Jet.ThroughPair
open OAI.Algebra.BigradedComplex Skein.SignedDisk MeridianTrace.CupCap

def twoPointRow : BoundaryList := [.single true, .single false]

variable (F : Sector) {r : BoundaryList}

def layer (m : PlanarMatching r r) : Multiplicity → F.cell r r
  | .zero => F.through r
  | .one => F.matching m
  | .two => (F.stack r r r).obj (F.matching m, F.matching m)

structure GeneratingPair (F : Sector) (r : BoundaryList) where
  matching : PlanarMatching r r
  massey_basis : HasDualityBases (layer F matching)
  generates : (F.cell r r).Generates (diagramObj (layer F matching))

end Jet.ThroughPair

end

end OAI.Geometry.ExoticSphere
