import OAI.Geometry.ExoticSphere.AnnularWords.TorusSheets
import OAI.Geometry.ExoticSphere.Holonomy.LocalSystems

/-!
The negative meridian specifies the holonomy convention for evaluating the two oriented sheets.
-/

namespace OAI.Geometry.ExoticSphere

noncomputable section

set_option backward.isDefEq.respectTransparency false
set_option genInjectivity false

namespace Holonomy

open Set Function Filter _root_.Topology
open Manifold.Gluing Manifold.Cutting
open Skein Skein.EnhancedSewing AnnularWords
open OAI.Algebra.BigradedComplex OAI.CategoryTheory.BigradedDG

/-- The test path in the negative-$y$ direction. -/
def meridian : Path (X := torus.surface.X) (1, 0) (1, 0) :=
  { toFun := fun t => (Circle.exp (- (2 * Real.pi) * t), 0)
    continuous_toFun :=
      (Circle.exp.continuous.comp (continuous_const.mul continuous_subtype_val)).prodMk
        continuous_const
    source' := by simp
    target' := by simp }

variable {R : PhasedCategories} {K : BallOperations} {b : CylinderOps}
variable {D : AnnularModelAt R b models .bare}

/-- The torus sheet test for ordinary holonomy. -/
def SheetRule (Q : FilmEvaluation K R) (A : HolonomyReader D) : Prop :=
  ∀ (ρ : LocalSystem torus.surface.X) (p : PhasedFilm K (models.empty .bare) (models.empty .bare))
    (pos : Bool), SingleSheet p pos →
      A.read ρ (.vac D torus) (.vac D torus) (Q.eval p) =
        (if pos then (ρ.transport ⟦meridian⟧).inv else (ρ.transport ⟦meridian⟧).val).trace • 1

end Holonomy

end

end OAI.Geometry.ExoticSphere
