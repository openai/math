module

public import Mathlib.Analysis.InnerProductSpace.PiL2

/-!
# Physical space
-/

namespace OAI.MathematicalPhysics.NewtonianGravity

/-- Cartesian Euclidean space. -/
public abbrev V (d : ℕ) := EuclideanSpace ℝ (Fin d)

/-!
### Instance cache

Typeclass performance: route frequently synthesized structures through common
ancestors. All instances below are definitionally equal to the standard
ones. This particularly benefits defeq checks involving e.g. a topology
via normed-group structure versus the directly synthesized topology.

Like other instances, these assume standard canonical structures throughout,
including ℝ. They apply also to types unfolding to `EuclideanSpace ℝ ι` at instance
transparency. Scoped to OAI.MathematicalPhysics.NewtonianGravity.
-/

@[expose] public section

variable (ι : Type*)
local notation "E" => EuclideanSpace ℝ ι

scoped instance (priority := 1001) vAdditive : AddCommGroup E := inferInstance
scoped instance (priority := 1001) : AddCommMonoid E := (vAdditive ι).toAddCommMonoid
scoped instance (priority := 1001) : Add E := (vAdditive ι).toAdd
scoped instance (priority := 1001) : Zero E := (vAdditive ι).toZero
scoped instance (priority := 1001) : Neg E := (vAdditive ι).toNeg
scoped instance (priority := 1001) : Sub E := (vAdditive ι).toSub

scoped instance (priority := 1001) vModReal : Module ℝ E := inferInstance
scoped instance (priority := 1001) : SMul ℝ E := (vModReal ι).toSMul

scoped instance (priority := 1001) vUniform : UniformSpace E := inferInstance
scoped instance (priority := 1001) : TopologicalSpace E :=
  (vUniform ι).toTopologicalSpace

variable [Fintype ι]
noncomputable section

scoped instance (priority := 1001) : Norm E := inferInstance
scoped instance (priority := 1001) vPseudo : PseudoMetricSpace E :=
  { (inferInstance : PseudoMetricSpace E) with
    toUniformSpace := inferInstance }
scoped instance (priority := 1001) : Dist E := (vPseudo ι).toDist
scoped instance (priority := 1001) : MetricSpace E :=
  { (inferInstance : MetricSpace E) with
    toPseudoMetricSpace := inferInstance }

scoped instance (priority := 1001) vNormed : NormedAddCommGroup E :=
  { (inferInstance : NormedAddCommGroup E) with
    toMetricSpace := inferInstance
    toAddCommGroup := inferInstance
    toNorm := inferInstance }
scoped instance (priority := 1001) : SeminormedAddCommGroup E :=
  (vNormed ι).toSeminormedAddCommGroup

scoped instance (priority := 1001) : NormedSpace ℝ E :=
  { (inferInstance : NormedSpace ℝ E) with toModule := vModReal ι }
scoped instance (priority := 1001) vIps : InnerProductSpace ℝ E :=
  { (inferInstance : InnerProductSpace ℝ E) with toNormedSpace := inferInstance }
scoped instance (priority := 1001) : Inner ℝ E := (vIps ι).toInner

end

end

end OAI.MathematicalPhysics.NewtonianGravity
