import OAI.Geometry.ExoticSphere.Annulus.ParallelCores
import OAI.Geometry.ExoticSphere.Annulus.PlateAction
import OAI.Geometry.ExoticSphere.PageCuts.PageComparison

/-!
Deduce bounds for the graded morphisms of parallel cores and the vacuum from the comparison across
cuts.
-/

namespace OAI.Geometry.ExoticSphere

noncomputable section

set_option backward.isDefEq.respectTransparency false

namespace Annulus.ParallelCores

private theorem circular_core :
    PageCuts.AnnularWordRealization CategoryTheory.BigradedDG.perfectHulls
      (parallelCores.model .bare) :=
  diagrams.rowInvariance.circular _

theorem power_degree_bound :
    PageCuts.NonpositiveFirstDegree MixedDiagrams.diagramActions (parallelCores.model .bare) :=
  PageCuts.beltComparison.nonpositiveFirstDegree circular_core MixedDiagrams.fits
    PlanarLines.plateComparisonCriterion

theorem vacuum_degree_bound :
    PageResolution.vacuumDegreeBound CategoryTheory.BigradedDG.perfectHulls
      Excision.phaseLift.phased :=
  power_degree_bound.vacuum_degree_bound pageFamily compatiblePages

theorem plate_comparison_at_one :
    PageCuts.PlacementInjectiveAtOne MixedDiagrams.diagramActions diagrams.operations
      (parallelCores.model .bare) :=
  PageCuts.beltComparison.placementInjectiveAtOne circular_core MixedDiagrams.fits
    PlanarLines.plateComparisonCriterion

theorem degree_zero_lines :
    PageCuts.GeneratesLines MixedDiagrams.diagramActions (parallelCores.model .bare) :=
  PageCuts.beltComparison.generatesLines circular_core MixedDiagrams.fits
    PlanarLines.plateComparisonCriterion MixedDiagrams.full

end Annulus.ParallelCores

end

end OAI.Geometry.ExoticSphere
