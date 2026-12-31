module

public import Mathlib.Analysis.Normed.Module.Basic

/-!
# Typeclass search tuning for normed spaces

Optional. In files working on normed spaces, especially with abstract
spaces `[NormedAddCommGroup E] [NormedSpace ℝ E]` etc., try
`open scoped OAI.MathematicalPhysics.NewtonianGravity.FastNormed`. It tweaks instance priorities toward
paths likely to succeed quickly for such spaces (e.g., for the additive
group try normed-group projections before trying to show it's a ring).

Assumes canonical mathlib structures throughout. As usual, don't mix
multiple incompatible structures on the same type. Even under this
assumption, as with any instance priority changes, some elaboration may
instead slow down or fail. These changes are local to wherever this
scope is opened.
-/

public section

namespace OAI.MathematicalPhysics.NewtonianGravity.FastNormed

-- Decrease priority from default (leave concrete instances alone).
attribute [scoped instance 900]
  Distrib.toAdd MulZeroClass.toZero
  AddGroupWithOne.toAddGroup AddMonoidWithOne.toAddMonoid
  LinearOrderedAddCommGroupWithTop.toAddCommMonoid
  LinearOrderedAddCommMonoidWithTop.toAddCommMonoid
  Semiring.toAddCommMonoid NonUnitalNonAssocSemiring.toAddCommMonoid
  AddCommMonoidWithOne.toAddCommMonoid
  SeminormedRing.toPseudoMetricSpace NonUnitalSeminormedRing.toPseudoMetricSpace
  SeminormedCommGroup.toPseudoMetricSpace
  IsSemitopologicalSemiring.toContinuousAdd IsTopologicalSemiring.toContinuousAdd
  Algebra.toSMul MulSemiringAction.toDistribMulAction

-- Decrease to below the (low) normed-group projection priority.
attribute [scoped instance 5]
  Ring.toAddCommGroup NonUnitalNonAssocRing.toAddCommGroup AddCommGroupWithOne.toAddCommGroup

-- Increase slightly from 100.
attribute [scoped instance 101]
  NormedAddCommGroup.toSeminormedAddCommGroup
  SeminormedAddCommGroup.toIsTopologicalAddGroup
  IsBoundedSMul.continuousSMul ContinuousSMul.continuousConstSMul

end OAI.MathematicalPhysics.NewtonianGravity.FastNormed
