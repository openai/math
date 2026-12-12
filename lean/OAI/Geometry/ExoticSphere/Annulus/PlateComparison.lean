import OAI.Geometry.ExoticSphere.Annulus.BarDegreeBounds
import OAI.Geometry.ExoticSphere.PageCuts.SeparatingDiagrams

/-!
Specify the degree bounds required to compare the morphism complexes of two links before and after
placement across a pair of cuts.
-/

namespace OAI.Geometry.ExoticSphere

noncomputable section

set_option backward.isDefEq.respectTransparency false
namespace Annulus.ParallelCores.PlanarLines
open Skein.TangleCategory Skein.EnhancedSewing PageCuts

def PlateComparisonCriterion (R : PhasedCategories) : Prop :=
  ∀ (D : TwoSidedComparison) (w : Bool → PhasedTangle (closedSite .bare D.source.ambient)),
    (∀ ν, (w ν).tangle.w = (D.source.links ν).w) →
    BarComparison ((R.unaryPlacementAction .bare D.source.ambient.withoutBoundary D.target.ambient.withoutBoundary
          D.embed.embed).mapCohomology (i := w false) (i' := w true))

end Annulus.ParallelCores.PlanarLines

end

end OAI.Geometry.ExoticSphere
