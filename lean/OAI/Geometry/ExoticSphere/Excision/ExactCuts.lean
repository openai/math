import OAI.Geometry.ExoticSphere.Excision.SeamBalance
import OAI.Geometry.Skein.SeamFactorization

/-!
The transverse formula for a seam split identifies the pairing on morphisms after cutting.
-/

namespace OAI.Geometry.ExoticSphere

noncomputable section

namespace Excision.Cut

open Skein.EnhancedSewing Decomposition Skein.Collar

attribute [local instance] Skein.CylinderMovie.hasMovieOperations
  Skein.BallGerm.isotopyAndCompression Skein.BallGerm.ballRealization
  Skein.CylinderReparam.intervalActions

variable {h : PhaseMode} {w : PhasedSite h} {Y : Manifold.Collars.OrientedManifold 2}
  {σ : Skein.EnhancedSewing.Seam w Y}

theorem transverse_formula (c : σ.Split) :
    (Seam.movieAction h).HasTransverseEvaluation c :=
  MovieEvaluation.hasTransverseEvaluation
    (Skein.SignedDisk.Cylinder.movieRealization.skeinPresentation h) (Seam.movieAction h)
    (Seam.has_reflectedAdjoints h) c

theorem cutHom (c : σ.Split) : Seam.ExcisionLaw (Seam.balance c) :=
  (Seam.slideSquares c).crossingCutHom Seam.evaluation_trace (transverse_formula c)

end Excision.Cut

namespace Excision

theorem exact_seamCuts : Skein.EnhancedSewing.ExactCuts seamBalance :=
  fun s => Cut.cutHom s.canonical

end Excision

end

end OAI.Geometry.ExoticSphere
