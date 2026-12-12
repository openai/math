import OAI.Geometry.ExoticSphere.Charge.HandleAction
import OAI.Geometry.ExoticSphere.Charge.Localization
import OAI.Geometry.ExoticSphere.Charge.ReflectionNaturality
import OAI.Geometry.ExoticSphere.Excision.PlacementActions
import OAI.Geometry.ExoticSphere.Sweep.WidthTwo
import OAI.Geometry.ExoticSphere.Width.PageSeries

/-!
The three boundary placements and their localized actions determine the handle coefficients.
-/

namespace OAI.Geometry.ExoticSphere

noncomputable section

set_option backward.isDefEq.respectTransparency false

namespace Charge
namespace Handle

def sweepData :
    SweepData Width.PageSeries.sweepHypotheses (Diagonal.localization localizedCollars.annular
        Localization.diagonal_commutes) :=
  sweepDataOfComparison (M := Excision.phaseLift) (Q := Excision.cylinderAction.eval_phasedFilm)
    (d := Annulus.parallelCores.model) (r := Excision.bandAdjunctions.cylinderOps)
    Width.PageSeries.sweepHypotheses Annulus.annularHolonomy (Sweep.cyclicSweep AnnularWords.models)
      Sweep.sweep_graph_descent
    localizedCollars.annular Localization.diagonal_commutes
      (Excision.Chamber.chamberPair.cylinderAlgebra .lifted)
      (Excision.Chamber.reflection.cylinderRealization .lifted)
    (Sweep.agreesOnTorus AnnularWords.models) (Diagonal.reflectionNaturality
        Excision.Chamber.reflection)

end Handle

def handleCoefficients :
    Collar.HandleCoefficients localizedCollars Decomposition.Bars.decomposition :=
  Handle.transportCoefficient (M := Excision.phaseLift) localizedCollars.annular
    (Excision.Phase.algebraAction .lifted) Localization.diagonal_commutes Handle.sweepData
    CategoryTheory.BigradedDG.moduleLocalization

end Charge

end

end OAI.Geometry.ExoticSphere
