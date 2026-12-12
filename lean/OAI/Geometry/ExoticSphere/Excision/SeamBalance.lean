import OAI.Geometry.ExoticSphere.Excision.BandAdjunctions
import OAI.Geometry.Skein.Collar.GluingPath
import OAI.Geometry.Skein.Collar.Resolution
import OAI.Geometry.Skein.CollaredCut.SpatialExcision
import OAI.Geometry.Skein.SeamExcision

/-!
The two actions along a seam satisfy compatible slide squares and define a balanced pairing.
-/

namespace OAI.Geometry.ExoticSphere

noncomputable section

namespace Excision.Seam

open Skein.EnhancedSewing Skein.SpatialAlgebra Skein.SeamGrammar Decomposition OAI.CategoryTheory.DG
  Skein.Collar

attribute [local instance] Skein.CylinderMovie.hasMovieOperations
  Skein.BallGerm.isotopyAndCompression Skein.BallGerm.ballRealization
  Skein.CylinderReparam.intervalActions
attribute [local irreducible] Chamber.chamberExtension Chamber.enhancedModel

theorem evaluation_trace :
    EvaluatesPaths (R := Chamber.reflection) (r := cylinderAction.eval_phasedFilm)
      Cylinder.movieEvaluation := by
  intro h s x y j
  exact Chamber.cylinderEvaluation.evaluate_trace (x := x)
    (y := y) Cylinder.reflection_compatibility j

abbrev movieAction (h : PhaseMode) := Chamber.enhancedModel.movieEvaluation evaluation_trace h

theorem has_reflectedAdjoints (h : PhaseMode) : (movieAction h).HasDuals :=
  MovieEvaluation.hasDuals (Skein.SignedDisk.Cylinder.movieRealization.skeinPresentation h)
    Skein.CupCap.homotopyInvariance Skein.CupCap.degreeLaw (movieAction h)

theorem moritaExcision (h : PhaseMode) :
    Skein.CollaredCut.Excises (Skein.SpatialAlgebra.labelledDiagram (Chamber.chamberPair.globalDiagram h)).activeCat :=
  Skein.CollaredCut.excises Skein.FramedDisk.hasShrinkHomotopies
    (Chamber.chamberExtension.diskGenerated.on_labelledDiagram h).respectsDiskTests
    (Chamber.chamberPair.isLocal h).labelledDiagram

theorem erasureExcision (h : PhaseMode) :
    SatisfiesExcision (Chamber.enhancedModel.classDiagram h) :=
  Chamber.enhancedModel.resolves (moritaExcision h) (has_reflectedAdjoints h)

theorem rigidSegal (h : PhaseMode) :
    Skein.SeamAction.ExcisionLaws (Chamber.enhancedModel.classDiagram h) :=
  Chamber.enhancedModel.seamExcision Chamber.chamberExtension.covered (erasureExcision h)

theorem enhancedRigidSegal (h : PhaseMode) :
    Skein.SeamAction.ExcisionLaws (Chamber.enhancedModel.completedDiagram h) :=
  Chamber.enhancedModel.seamExcision_completion (rigidSegal h)

variable {h : PhaseMode} {w : PhasedSite h} {Y : Manifold.Collars.OrientedManifold 2}
  {σ : Skein.EnhancedSewing.Seam w Y}

/-- Enhanced joining signal at every split. -/
abbrev compatibleSquares (c : σ.Split) :=
  Chamber.enhancedModel.compatibleComparison c (erasureExcision h)

abbrev slideSquares (c : σ.Split) := (compatibleSquares c).toComparison

def balance (c : σ.Split) :
    σ.Balance Skein.Cylinder.labelOperations cylinderAction.eval_phasedFilm :=
  (slideSquares c).crossingBalance evaluation_trace

end Excision.Seam

/-! For each seam use the canonical cut, exact slide square after erasure, and walk. -/

namespace Excision

def seamBalance :
    Skein.EnhancedSewing.Joining bandAdjunctions.cylinderOps cylinderAction.eval_phasedFilm where
  atSeam s := Seam.balance s.canonical

end Excision

end

end OAI.Geometry.ExoticSphere
