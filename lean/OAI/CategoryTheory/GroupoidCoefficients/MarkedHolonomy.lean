import OAI.Geometry.ExoticSphere.Holonomy.OrderZeroCoordinates
import OAI.Geometry.ExoticSphere.Holonomy.SheetEvaluation
import OAI.Geometry.ExoticSphere.JetCharts.LocalizedBounds

/-!
Holonomy determines the action on the distinguished marked object.
-/

namespace OAI.CategoryTheory.GroupoidCoefficients

noncomputable section

set_option genInjectivity false

open scoped Classical
open Function

open OAI.Geometry.Skein.EnhancedSewing OAI.Geometry.ExoticSphere.AnnularWords
  OAI.Algebra.BigradedComplex BigradedDG _root_.CategoryTheory DG
  OAI.Geometry.ExoticSphere.JetBounds
open OAI.Geometry.ExoticSphere.Holonomy OAI.Geometry.ExoticSphere.Holonomy.FilteredCharts
  OAI.Geometry.ExoticSphere.JetCharts DG.DerivedBimodule

set_option backward.isDefEq.respectTransparency false

variable {K : Geometry.Skein.BallOperations} {R : PhasedCategories} {b : CylinderOps}
variable {C : ∀ h, AnnularModelAt R b models h} {Q : FilmEvaluation K R}
variable (P : SheetEvaluation Q C)

lemma mark_of_read {w : Morita.AlgebraCohomology (cylinderVacuumEnd R torus)}
    (h : Realization.Reads (P.holonomyReader .lifted) torus w
        (fun ρ => Geometry.ExoticSphere.JetCharts.traceProduct
          (ρ.transport (annularLoopBasis.generators 0)))) :
    w.val = P.hol.pin.val := by
  refine sub_eq_zero.mp ((P.holonomyReader .lifted).faithful P.chart_decomposable (.vac _ torus) (.vac _ torus)
    _ (Morita.Homogeneous.sub h.1 P.hol.pin.degree) ?_)
  intro ρ
  rw [map_sub, h.2]
  exact sub_eq_zero.mpr (P.read_twin ρ _ (oppositeSheets_pairedSheet models K)).symm

variable {L : CurrentCharacterization} {T : JetRealization L ⟨models, C⟩}
variable {Z : AnnulusInTorus models}

def holonomyAction (j : IntegrationFiltration T Z)
    {q : Realization R} {s : torus.Decomposable}
    (z : q.TorusIdentification s j.compareVacuum) (chim : q.ReadsVacuum (P.holonomyReader .lifted))
    (E : CoefficientFamilies) (band : E.Band)
    (σ : BouquetVacuum.FullyFaithful)
    (bridge : ∀ p n, DerivedBimodule.adjointClass z.d ⋈ₘ (E.layers.edge .annulus p n).zeroMark =
      (j.filtration.layer p n).zeroMark) :
    AnnularComparison E.layers j P.hol.pin where
  comparison := z.d
  iso := z.d_iso σ
  edge_eq := bridge
  mark_eq := mark_of_read P (z.read chim)
  compatible := surfaceAlgebras_compatible
  lowerBound := E.edge_vanishesBelow band .annulus

end

end OAI.CategoryTheory.GroupoidCoefficients
