import OAI.CategoryTheory.BigradedDG.LayerDetection
import OAI.Geometry.ExoticSphere.Annulus.TwoSidedDuality
import OAI.Geometry.ExoticSphere.Jet.ArcCover
import OAI.Geometry.ExoticSphere.Jet.Diagonals
import OAI.Geometry.ExoticSphere.Jet.QuadraticCorner
import OAI.Geometry.Skein.SolidTorus.LayerFunctors

/-!
The core and exchange estimates give nonnegative generation for the annular tubes in the western
piece.
-/

/-! ## Tube setup -/

namespace OAI.Geometry.ExoticSphere

noncomputable section

set_option backward.isDefEq.respectTransparency false
set_option maxRecDepth 4000
namespace Western.Tube

def annularData :
    Skein.SolidTorus.AnnularOperations.Realization Annulus.MixedDiagrams.diagramActions
      Annulus.MixedDiagrams.mixedEvaluation where
  P := Annulus.MixedDiagrams.diagramSystem
  full := Annulus.MixedDiagrams.full
  fits := Annulus.MixedDiagrams.fits
  b := Excision.bandAdjunctions.cylinderOps
  dualityLaws := Annulus.BandDuality.dualityLaws Excision.phaseLift (F := Annulus.MixedDiagrams.diagramActions) Annulus.MixedDiagrams.diagramSystem Excision.bandAdjunctions
  k := Annulus.parallelCores.model .bare
  parallelEvaluation := Skein.SolidTorus.ParallelReduction.parallelEvaluation (F := Annulus.MixedDiagrams.diagramActions) Annulus.MixedDiagrams.diagramSystem Annulus.MixedDiagrams.mixedEvaluation Annulus.MixedDiagrams.fits (Annulus.parallelCores.model .bare) Annulus.ParallelCores.vacuum_retract
  lines := (Annulus.parallelCores.model .bare).lines_simpleSystem CategoryTheory.BigradedDG.perfectHulls <|
    Jet.ParallelCore.diagonal_bound_of_parallel Annulus.ParallelCores.coreHomSupport (JetBounds.lowDiagonals_of_cornerBound Jet.complementary_corner Jet.complementary_trace_bound Jet.alternatingTrace Jet.parallelDiagonals) .bare
  ridge := CategoryTheory.BigradedDG.layerDetectors
  transportGeneration := Annulus.MixedDiagrams.tube_transfer

end Western.Tube

end

end OAI.Geometry.ExoticSphere

/-! ## Tube lemma -/

namespace OAI.Geometry.ExoticSphere

noncomputable section

set_option backward.isDefEq.respectTransparency false
set_option maxRecDepth 4000
namespace Western.TubeGeneration

theorem tube_generates : Skein.SolidTorus.CableGeneration Annulus.MixedDiagrams.mixedEvaluation :=
  Tube.annularData.cableGeneration (Annulus.parallelCores.model .lifted)

end Western.TubeGeneration

end

end OAI.Geometry.ExoticSphere
