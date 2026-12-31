module

public import Mathlib.Analysis.Normed.Module.Basic

/-!
# Exact instance caches
-/

public section

namespace OAI.MathematicalPhysics.NewtonianGravity

/--
Helper for exact instance caches. `cache_space (priority := 1001) E` sets up scoped
instances for a particular (possibly parametrized) normed real vector space, routing
through common instances to speed up synthesis. As with other caches, assumes standard
canonical structures throughout (including for aliases).

Compared to `FastBox`, these instances can target synthesis on specific spaces, which
can help in mixed contexts. As usual, profile: more instances aren't always faster.
-/
scoped macro "cache_space " "(" &"priority" " := " p:prio ") " E:term : command => `(
  section
  scoped instance (priority := $p) : NormedAddCommGroup $E := inferInstance
  scoped instance (priority := $p) : SeminormedAddCommGroup $E :=
    NormedAddCommGroup.toSeminormedAddCommGroup
  scoped instance (priority := $p) : Norm $E :=
    (inferInstance : NormedAddCommGroup $E).toNorm
  scoped instance (priority := $p) : MetricSpace $E :=
    (inferInstance : NormedAddCommGroup $E).toMetricSpace
  scoped instance (priority := $p) : PseudoMetricSpace $E :=
    (inferInstance : NormedAddCommGroup $E).toPseudoMetricSpace
  scoped instance (priority := $p) : UniformSpace $E :=
    (inferInstance : NormedAddCommGroup $E).toUniformSpace
  scoped instance (priority := $p) : Dist $E :=
    (inferInstance : NormedAddCommGroup $E).toDist
  scoped instance (priority := $p) : AddCommGroup $E :=
    (inferInstance : NormedAddCommGroup $E).toAddCommGroup
  scoped instance (priority := $p) : AddCommMonoid $E :=
    (inferInstance : NormedAddCommGroup $E).toAddCommMonoid
  scoped instance (priority := $p) : Zero $E :=
    (inferInstance : NormedAddCommGroup $E).toZero
  scoped instance (priority := $p) : Add $E :=
    (inferInstance : NormedAddCommGroup $E).toAdd
  scoped instance (priority := $p) : Neg $E :=
    (inferInstance : NormedAddCommGroup $E).toNeg
  scoped instance (priority := $p) : Sub $E :=
    (inferInstance : NormedAddCommGroup $E).toSub
  scoped instance (priority := $p) : TopologicalSpace $E :=
    (inferInstance : NormedAddCommGroup $E).toUniformSpace.toTopologicalSpace
  scoped instance (priority := $p) : NormedSpace ℝ $E := inferInstance
  scoped instance (priority := $p) : Module ℝ $E := NormedSpace.toModule
  scoped instance (priority := $p) : SMul ℝ $E :=
    (inferInstance : Module ℝ $E).toSMul
  end)

end OAI.MathematicalPhysics.NewtonianGravity
