import OAI.Geometry.Skein.Sector.CorePair

/-!
Choose a radius inside the framed tube that contains both parallel cores.
-/

namespace OAI.Geometry.ExoticSphere

noncomputable section
namespace ParallelCore.Tube
open Skein.Retiming Skein.Sector Skein Skein.SeparatingCut
open Skein.Sector.Meridian

def tubeRadius : ℝ := 9/10

theorem tubeRadius_lt_one : tubeRadius < 1 := by norm_num [tubeRadius]

theorem outerRadius_lt_tubeRadius : OppositeFramings.outRadius < tubeRadius := by
  norm_num [OppositeFramings.outRadius, tubeRadius]

def pairedProfile : PhasedBoundaryLink tubeRadius :=
  PhasedBoundaryLink.cores outerRadius_lt_tubeRadius

end ParallelCore.Tube

end

end OAI.Geometry.ExoticSphere
