import OAI.Geometry.ExoticSphere.JetCharts.GenericParameters
import OAI.Geometry.ExoticSphere.JetCharts.LocalizedBounds

/-!
The localized annular comparison determines the generic parameter system.
-/

namespace OAI.Geometry.ExoticSphere

noncomputable section

namespace JetCharts.AnnularComparison.LocalizedComparison

open OAI.Algebra.BigradedComplex OAI.CategoryTheory.BigradedDG JetBounds Skein.EnhancedSewing
  AnnularWords OAI.CategoryTheory.DG OAI.CategoryTheory.DG.DerivedBimodule _root_.CategoryTheory
  Charge.Collar

variable {R : PhasedCategories} {b : CylinderOps} {D : AnnularModel R b}
variable {L : CurrentCharacterization} {T : JetRealization L D} {Z : AnnulusInTorus D.models}
  {c : SurfaceAlgebras}
variable {a : c.Layers} {j : IntegrationFiltration T Z} {pin : Morita.DegreeZeroClass
    (vacuumEnd D.models R) ()}
    {r : AnnularComparison a j pin}
variable {H : Morita.PerfectHulls} {w : AnnularAction H b pin}

attribute [local instance] pureDegreeLeg

def genericParameters (k : r.LocalizedComparison) (j : JetBounds.LocalizedComparison w k.record) :
    GenericParameters (0 : Legs .annulus) j.slotEstimate where
  parameterMap := representative k.parametersMap
  loc := by rw [allowedDenominators_generic 0]; exact k.localizes_parameters
  coordinates _ := rfl

end JetCharts.AnnularComparison.LocalizedComparison

end

end OAI.Geometry.ExoticSphere
