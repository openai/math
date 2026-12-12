import OAI.Geometry.ExoticSphere.Charge.CablePlacement
import OAI.Geometry.ExoticSphere.Charge.Localization
import OAI.Geometry.ExoticSphere.Excision.PlacementActions

/-!
Extension along the joint localization and restriction to the boundary algebra give the cable
coefficient.
-/

namespace OAI.Geometry.ExoticSphere

noncomputable section

set_option backward.isDefEq.respectTransparency false

namespace Charge

namespace Cable

lemma trace_regular :
    CategoryTheory.BigradedDG.Morita.TensorFractions.CentralDegreeZero
      (slotTrace localizedCollars) :=
  Localization.diagonal_commutes

def pairAlgebra : CableEvaluation.CableLocalization localizedCollars :=
  localizedPair localizedCollars trace_regular CategoryTheory.BigradedDG.moduleLocalization

end Cable

def cableCoefficient : Collar.CableCoefficient localizedCollars :=
  Cable.cableAction localizedCollars (Excision.Phase.algebraAction .lifted) Cable.trace_regular
    CategoryTheory.BigradedDG.moduleLocalization Cable.pairAlgebra

end Charge

end

end OAI.Geometry.ExoticSphere
