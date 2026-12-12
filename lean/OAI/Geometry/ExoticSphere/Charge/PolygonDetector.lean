import OAI.CategoryTheory.BigradedDG.TensorBound
import OAI.Geometry.ExoticSphere.Jet.DiskComparison
import OAI.Geometry.ExoticSphere.JetCharts.AnnularLocalization

/-!
The parameter domain provides a detector for the polygon class.
-/

namespace OAI.Geometry.ExoticSphere

noncomputable section

set_option backward.isDefEq.respectTransparency false
set_option maxRecDepth 4096

namespace Charge
open OAI.Algebra.BigradedComplex OAI.CategoryTheory.BigradedDG
open Skein.EnhancedSewing AnnularWords

attribute [local instance] JetCharts.pureDegreeLeg

def polygonDetector : Detection.PolygonVacuum.CapDenominators localizedCollars.annular.parameter Jet.slotComparison.slotEstimate.first :=
  Eq.rec (motive := fun t _ => Detection.PolygonVacuum.CapDenominators t Jet.slotComparison.slotEstimate.first)
    ((Jet.AnnularChart.chartData.genericParameters Jet.slotComparison).genericLocalization
        tensor_cofiber_bound) Jet.slotComparison.slotEstimate_mark

end Charge

end

end OAI.Geometry.ExoticSphere
