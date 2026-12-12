import OAI.Geometry.ExoticSphere.Annulus.ParallelCores
import OAI.Geometry.ExoticSphere.Holonomy.GeometricHolonomy
import OAI.Geometry.ExoticSphere.Holonomy.MeridianCalculation
import OAI.Geometry.ExoticSphere.Holonomy.PuncturedPlane
import OAI.Geometry.ExoticSphere.Holonomy.SheetEvaluation

/-!
Descend the annular readings to obtain ordinary holonomy and the torus sheet comparison.
-/

namespace OAI.Geometry.ExoticSphere.Annulus.Holonomy

open _root_.OAI.Geometry.ExoticSphere.Holonomy

theorem torus_decomposable : torus.Decomposable := ⟨annulusHeightDecomposition⟩

end OAI.Geometry.ExoticSphere.Annulus.Holonomy

namespace OAI.Geometry.ExoticSphere

noncomputable section

set_option backward.isDefEq.respectTransparency false

namespace Annulus.Holonomy
open Skein.EnhancedSewing AnnularWords Decomposition _root_.OAI.Geometry.ExoticSphere.Holonomy

attribute [local instance] Skein.CylinderMovie.hasMovieOperations
  Skein.BallGerm.isotopyAndCompression Skein.BallGerm.ballRealization
  Skein.CylinderReparam.intervalActions
attribute [local irreducible] Excision.Chamber.chamberExtension

def sheetEvaluationOfTorus {b : CylinderOps} {D : ∀ h, AnnularModelAt Excision.phaseLift.phased b
      models h}
    (g : Holonomy.CompatibleReaders D (Excision.Monodromy.liftFamily Excision.Chamber.reflection)
        Excision.Chamber.reflection.forgetfulTransport)
    (hs : torus.Decomposable) : Holonomy.SheetEvaluation Excision.cylinderAction.eval_phasedFilm D where
  holonomyReader := g.holonomyReader
  matched := g.matched
  chart_decomposable := hs
  sheets :=
    Holonomy.StrandDiagrams.read_single_loop (Skein.SignedDisk.Cylinder.movieRealization.skeinPresentation .bare) hs Excision.Cylinder.movieEvaluation
      (Excision.Monodromy.liftFamily Excision.Chamber.reflection .bare) (ParallelCores.eval_lift .bare) (g.holonomyReader .bare)
      (g.motion .bare) (g.symmetry .bare)
  clear := CompatibleReaders.clear_twin Excision.phaseLift Excision.cylinderAction (d := Excision.Chamber.reflection.forgetfulTransport)
    ParallelCores.traces g hs

end Annulus.Holonomy

end

end OAI.Geometry.ExoticSphere

namespace OAI.Geometry.ExoticSphere

noncomputable section

set_option backward.isDefEq.respectTransparency false

namespace Annulus

attribute [local instance] Skein.CylinderMovie.hasMovieOperations
  Skein.BallGerm.isotopyAndCompression Skein.BallGerm.ballRealization
  Skein.CylinderReparam.intervalActions

namespace Holonomy
open _root_.OAI.Geometry.ExoticSphere.Holonomy

def comparisonData :
    Holonomy.HolonomyComparison.ComparisonData (Holonomy.comparisonDisplay ParallelCores.holonomyData) :=
  ExoticSphere.Holonomy.comparisonData Excision.Chamber.enhancedModel
    Excision.Chamber.chamberExtension.covered Excision.Seam.erasureExcision
    ParallelCores.holonomyData

def sheetEvaluation :
    Holonomy.SheetEvaluation Excision.cylinderAction.eval_phasedFilm ParallelCores.holonomyData.diskModels :=
  sheetEvaluationOfTorus Annulus.Holonomy.comparisonData.compatibleReaders torus_decomposable

end Holonomy

def annularHolonomy :
    AnnularWords.TorusModel Excision.cylinderAction.eval_phasedFilm parallelCores :=
  Holonomy.sheetEvaluation.hol

end Annulus

end

end OAI.Geometry.ExoticSphere
