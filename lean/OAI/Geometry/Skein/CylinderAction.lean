import OAI.Geometry.Skein.CylinderMovie.GradedEvaluation
import OAI.Geometry.Skein.OrientedPages
import OAI.Geometry.Skein.SeamNormalization.CylinderInsertion
import OAI.Geometry.Skein.SeamNormalization.InsertionProfiles

/-!
The cylinder action compares insertion into a doubled module with evaluation through the identity
gate.
-/

namespace OAI.Geometry.Skein.PrismEvaluation

open scoped OAI.CategoryTheory.BigradedDG.Morita

noncomputable section

set_option backward.isDefEq.respectTransparency false
set_option genInjectivity false

open Manifold.Gluing Manifold.Cutting Filter
open Skein TangleCategory EnhancedSewing PhasedTangle CylinderMovie
open CupCap
open OAI.Algebra.BigradedComplex OAI.CategoryTheory.BigradedDG

variable {K : BallOperations} {h : PhaseMode} {r : PhasedCategories} {R : FilmEvaluation K r}
variable {Z : OpenManifold 2} {M : Manifold.Collars.OrientedBody Z}
  {Y : Manifold.Collars.OrientedManifold 3}
variable {s : Manifold.Collars.OrientedCut Y M.neg M} {c : Gluing}

variable [HasMovieOperations]

def CylinderAction (P : GradedEvaluation R) (D : DoubleModule r c s h) :=
  ∀ (p q : SurfacePoints h M.frame) (a : SeamNormalization.CylinderTangle p q) (t : SmoothCutoff),
    Covers t a.flat →
  ∀ (x y : EnhancedSewing.PhasedTangle (endAt M p)),
    ∀ᶠ d in SeamNormalization.nearZero, ∃ (b : ℝ × ℝ → ℝ) (u : UnaryOp (endAt M p) (endAt M q))
      (F : WireMovie K (c.join s p x.minus y) (c.join s q (u.obj x).minus (u.obj y))),
      SeamNormalization.SweepLift t d b ∧
      SeamNormalization.CompressesCollar (p := p) (q := q) (M := M) d (phasedUnary u) ∧
      SeamNormalization.SeamMovie (s.capSpan.seam h) a d b F ∧
      ∀ f, P.evaluate F ▷ D.doubleMap x.minus y f =
        D.doubleMap (u.obj x).minus (u.obj y) ((r.one u).mapCohomology f)

end

end OAI.Geometry.Skein.PrismEvaluation
