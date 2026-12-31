module

public import OAI.MathematicalPhysics.VacuumCollapse.StableAttractors.Accelerate

/-!
# Optional: prioritize additive paths during instance search

In code polymorphic over normed spaces, even simple operations like addition can
require many unsuccessful instance synthesis attempts, e.g. first trying to
reach `AddCommMonoid` via `Semiring` or `AddCommGroup` via `Ring`. Here we slightly
deprioritize such routes, to try more direct paths via the additive hierarchy
first. Similarly for `PseudoMetricSpace`.

We **raise** the priority of the direct step `NormedAddCommGroup` →
`AddCommGroup` above those routes, but still below more specific priority-1000
instances (for particular types). The changes in this file are intended not
to alter the final synthesized term in many common cases. Not guaranteed!
And `Accelerate` itself deliberately changes instance paths.

As usual when adjusting instances, measure first, assume canonical structures,
and mind potential effects on unification, tactics and performance (including
for downstream users, as signatures can change).
-/

public section

namespace OAI.MathematicalPhysics.VacuumCollapse.StableAttractors

namespace FastAdditive

attribute [scoped instance 999]
  NormedAddCommGroup.toAddCommGroup

attribute [scoped instance 990]
  Ring.toAddCommGroup
  NonUnitalNonAssocRing.toAddCommGroup
  AddCommGroupWithOne.toAddCommGroup
  LinearOrderedAddCommGroupWithTop.toAddCommMonoid
  LinearOrderedAddCommMonoidWithTop.toAddCommMonoid
  Semiring.toAddCommMonoid
  NonUnitalNonAssocSemiring.toAddCommMonoid
  AddCommMonoidWithOne.toAddCommMonoid
  AddGroupWithOne.toAddGroup
  AddMonoidWithOne.toAddMonoid
  Distrib.toAdd
  SeminormedRing.toPseudoMetricSpace
  NonUnitalSeminormedRing.toPseudoMetricSpace
  SeminormedCommGroup.toPseudoMetricSpace

end FastAdditive

end OAI.MathematicalPhysics.VacuumCollapse.StableAttractors
