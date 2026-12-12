import OAI.Geometry.Skein.CylinderMovie.GradedEvaluation
import OAI.Geometry.Skein.OrientedPages
import OAI.Geometry.Skein.SeamNormalization.CylinderInsertion
import OAI.Geometry.Skein.SeamNormalization.InsertionProfiles

/-!
Compatibility of the boundary action with transport across a seam.
-/

namespace OAI.Geometry.Skein.BoundaryAction

open scoped OAI.CategoryTheory.BigradedDG.Morita

noncomputable section

set_option backward.isDefEq.respectTransparency false

open Manifold.Gluing Manifold.Cutting
open Function Set Filter _root_.Topology

open EnhancedSewing hiding chargeDifference
open BallGerm CylinderMovie PhasedTangle Skein TangleCategory
open OAI.Algebra.BigradedComplex OAI.CategoryTheory.BigradedDG
open CupCap

variable [HasMovieOperations] {K : BallOperations} {h : PhaseMode}
variable {b : OpenManifold 2} {YL YR Y : Manifold.Collars.OrientedManifold 3}
  {L M N : Manifold.Collars.OrientedBody b}
  {r : PhasedCategories} {R : FilmEvaluation K r} {B : GluingAdjoints r}
  {s : CutTriple YL YR Y L M N} {H : Morita.LeftModule (r.closedCategory h YL)}
    {H' : Morita.LeftModule (r.closedCategory h YR)}

def RespectsSeam (P : GradedEvaluation R) (J : SewnModule B s H H') :=
  ∀ (p q : SurfacePoints h M.frame) (a : SeamNormalization.CylinderTangle p q) (t : SmoothCutoff),
    Covers t a.flat →
  ∀ (l : EnhancedSewing.PhasedTangle (endAt L p)) (m : EnhancedSewing.PhasedTangle (endAt M p))
    (n : EnhancedSewing.PhasedTangle (endAt N p)),
  ∀ᶠ d in SeamNormalization.nearZero,
    ∃ (l' : EnhancedSewing.PhasedTangle (endAt L q)) (m' : EnhancedSewing.PhasedTangle (endAt M q))
      (n' : EnhancedSewing.PhasedTangle (endAt N q))
      (F : WireMovie K (B.gluing.join s.outside p l n) (B.gluing.join s.outside q l' n'))
      (FL : WireMovie K (B.gluing.join s.left p l m) (B.gluing.join s.left q l' m'))
      (FR : WireMovie K (B.gluing.join s.right p m.minus n) (B.gluing.join s.right q m'.minus n')),
      (∃ b, SeamNormalization.SweepLift t d b ∧ SeamNormalization.SeamMovie
          (s.pair.seam h) a d b F) ∧
      (∃ b, SeamNormalization.SweepLift t d b ∧ SeamNormalization.SeamMovie
          (s.pairL.seam h) a d b FL) ∧
      (∃ b, SeamNormalization.SweepLift t d b ∧ SeamNormalization.SeamMovie
          (s.pairR.seam h) a d b FR) ∧
      ∀ x y,
        P.evaluate F ▷ J.pairing l n m x y =
          J.pairing l' n' m' (P.evaluate FL ▷ x) (P.evaluate FR ▷ y)

end

end OAI.Geometry.Skein.BoundaryAction
