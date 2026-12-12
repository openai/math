import OAI.Geometry.Skein.FramedFamily.TubularCoordinates
import OAI.Geometry.Skein.WeightedTangle.CrossingTriangles

/-!
The circle condition expresses a connected framed loop as two copies of the empty tangle with
opposite grading shifts.
-/

namespace OAI.Geometry.Skein.WeightedTangle

open scoped OAI.CategoryTheory.BigradedDG.Morita

noncomputable section

set_option backward.isDefEq.respectTransparency false

open OAI.Algebra.BigradedComplex OAI.CategoryTheory.BigradedDG
open FramedFamily TangleCategory PhasedTangle

def CircleSummands {S : Morita.BundledCategory} (x y : S) : Prop :=
  ∃ u u' : S.cohomology x y, ∃ v v' : S.cohomology y x,
    Morita.Homogeneous (0, -1) u ∧ Morita.Homogeneous (0, 1) v ∧ v ⋄ u = S.one x ∧
    Morita.Homogeneous (0, 1) u' ∧ Morita.Homogeneous (0, -1) v' ∧ v' ⋄ u' = S.one x ∧
    v' ⋄ u = 0 ∧ v ⋄ u' = 0 ∧
    u ⋄ v + u' ⋄ v' = S.one y

def PlanarFraming (w : Frame (Inner Manifold.Collars.planeCylinder)) : Prop :=
  ∀ y ∈ support w, (show Skein.Euclidean 2 from y.1.val) 1 = 0 ∧
    w y (zip2 (0, 1), 0) = firstUnit

structure OrdinaryTheory.CircleSplitting (A : OrdinaryTheory) : Prop where
  pure : Morita.BundledCategory.Crossing.SimpleDegreeZeroEnd (A.tangleObj (WeightedTangle.emptyTangle Manifold.Collars.planeCylinder))
  splitsConnectedFramed (b : DecoratedTangle (emptyBoundary Manifold.Collars.planeCylinder)) :
    IsConnected (support (frame b)) → PlanarFraming (frame b) →
    CircleSummands (A.tangleObj (WeightedTangle.emptyTangle Manifold.Collars.planeCylinder)) (A.tangleObj b)

end

end OAI.Geometry.Skein.WeightedTangle
