import OAI.Geometry.Skein.CupCap.Naturality
import OAI.Geometry.Skein.CupCap.Sliding
import OAI.Geometry.Skein.CylinderMovie.TraceSquares

/-!
Homotopy invariance of movie evaluations and the sliding isotopy give the adjunction laws for the
cup and cap maps.
-/

namespace OAI.Geometry.Skein.CupCap

open scoped OAI.CategoryTheory.BigradedDG.Morita

noncomputable section

set_option backward.isDefEq.respectTransparency false

open Manifold.Gluing Manifold.Cutting Set Filter Function _root_.Topology
open Skein TangleCategory EnhancedSewing FramedFamily PhasedTangle Cylinder BallGerm CylinderMovie
open scoped ContDiff
open LittleDisks CylinderReparam

variable {h : PhaseMode} {K : BallOperations} {Y : Manifold.Collars.OrientedManifold 2}
variable {e : Cylinder.Boundary h Y} {x y : DecoratedTangle e.signature}

open OAI.Algebra.BigradedComplex OAI.CategoryTheory.BigradedDG

variable [IntervalOperations] [HasMovieOperations]

lemma MovieRepresentation.movie_mate {A : CylinderAlgebra h} (c : MovieRepresentation K A)
    (f : Movie K x y) (p : OrderedPair) :
    A.span (c.realize f) (A.one x.mirror) rfl p ⋄ c.cupMap x p =
      A.span (A.one y) (c.realize (rotateMovie f)) rfl p ⋄ c.cupMap y p := by
  obtain ⟨_, _, _, m⟩ := cup_slide f p
  have h := c.motion m
  rw [c.realize_splice, c.realize_splice, c.realize_cupSmoothCutoff, c.realize_cupSmoothCutoff,
    c.realize_concat, c.realize_concat, c.realize_idle, c.realize_idle] at h
  exact h.symm

omit [IntervalOperations] in
lemma reflect_eq (k : CylinderModels K) (f : Movie K x y) :
    reflect (k.reflection h) ((k.skeinPresentation h).movieClass f) =
      (k.skeinPresentation h).movieClass (rotateMovie f) := by
  refine Eq.trans ?_ (without_expected_type
    ((k.skeinPresentation h).placeUnary e.flip (mirror f)).symm)
  rw [k.mirror]

lemma mate (k : CylinderModels K) (f : (k.obj h).Hom x y) (p : OrderedPair) :
    (k.obj h).span f ((k.obj h).one x.mirror) rfl p ⋄
        (MovieRepresentation.ofStandard (k.skeinPresentation h)).cupMap x p =
      (k.obj h).span ((k.obj h).one y) (reflect (k.reflection h) f) rfl p ⋄
        (MovieRepresentation.ofStandard (k.skeinPresentation h)).cupMap y p := by
  induction f using (k.skeinPresentation h).induction with
  | release f =>
    rw [reflect_eq]
    exact (MovieRepresentation.ofStandard (k.skeinPresentation h)).movie_mate f p
  | zero => simp [CylinderAlgebra.span,reflect]
  | add r s hr hs =>
    simp only [CylinderAlgebra.span, reflect, map_add, LinearMap.add_apply] at *
    rw [hr, hs]
  | smul t r hr =>
    simp only [CylinderAlgebra.span, reflect, map_smul, LinearMap.smul_apply] at *
    rw [hr]

end

end OAI.Geometry.Skein.CupCap

/-! ## `AdjunctionLaws` from cylinder transport -/

namespace OAI.Geometry.Skein.CupCap

set_option backward.isDefEq.respectTransparency false

open CylinderReparam CylinderMovie

theorem adjunctionLaws_of_homotopy [HasMovieOperations] [IntervalOperations]
    (r : HomotopyInvariance) :
    AdjunctionLaws where
  gr c := c.gr_cupMap degreeLaw
  right c := c.bijective_right r degreeLaw snakeIsotopies
  left c := c.bijective_left r degreeLaw snakeIsotopies
  mate k := mate k
  quarter c := c.quarter
  nest c := c.nest r
  horizontal c _ _ _ _ _ _ p _ _ := c.horizontal_cupMap p
  squeeze c := c.squeeze_cupMap r
  phase c := c.phase_cupMap r

end OAI.Geometry.Skein.CupCap

namespace OAI.Geometry.Skein.CupCap

set_option backward.isDefEq.respectTransparency false

open CylinderReparam CylinderMovie

theorem homotopyInvariance [HasMovieOperations] : HomotopyInvariance where
  along s _ _ _ _ m r := by
    refine ⟨r.start, r.finish, ?_⟩
    have e := s.respectsRelations.motion r.whisker
    rw [s.splice, s.splice, s.trace, s.trace] at e
    exact e

theorem adjunctionLaws [HasMovieOperations] [IntervalOperations] : AdjunctionLaws :=
  adjunctionLaws_of_homotopy homotopyInvariance

end OAI.Geometry.Skein.CupCap
