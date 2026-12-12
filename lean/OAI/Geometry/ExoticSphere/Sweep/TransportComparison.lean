import OAI.Geometry.Skein.SpatialAlgebra.CalibratedEvaluation
import OAI.Geometry.Skein.WeightedTangle.IntegralCrossings
import OAI.Geometry.Skein.WeightedTangle.MovieEvaluation

/-!
Identify the ordinary value of a regular wire motion and compare its lift with transport through a
passage.
-/

namespace OAI.Geometry.ExoticSphere

noncomputable section

set_option backward.isDefEq.respectTransparency false
set_option backward.isDefEq.lazyProjDelta false
set_option genInjectivity false

namespace Sweep.Transport
open Skein Skein.TangleCategory Skein.EnhancedSewing Skein.PhasedTangle Skein.BallGerm
  Skein.CylinderMovie
open Skein.SpatialAlgebra Skein.WeightedTangle

variable {s : PhasedSite .bare} {K : BallOperations}

variable {S : PhasePair} {ρ : S.Reflection}
variable [HasMovieOperations] {k : CylinderModels K}
variable (n : Calibration k ρ)
variable [BallRealization] (rr : ReparamRefl K)

variable {A : OrdinaryTheory} (R : DenseEmbedding (bareTheory (S.isLocal .bare)) A)

def cylinderMap : MovieEvaluation K A :=
  R.movieEvaluation ((n.forward .bare).pushEvaluation (k.skeinPresentation .bare))

end Sweep.Transport

end

end OAI.Geometry.ExoticSphere
