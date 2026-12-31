module

public import Mathlib.Analysis.Matrix.Normed
public import Mathlib.Topology.Instances.Matrix

/-!
# Frobenius norm instances, fixing topology diamond

For matrices over RCLike. Use scope `Frobenius` **instead** of
`Matrix.Norms.Frobenius`. The latter gives instances whose topology is defeq
to the usual Matrix topology, but not at instance transparency (thus e.g.
`ContinuousENorm` synthesis fails; can complicate use of `Integrable`).
Here we use the same instances adjusted to use exactly the usual topology instance.
-/

@[expose] public section

noncomputable section

namespace OAI.Analysis.Langlands.Frobenius

variable {m n 𝕜 R : Type*} [Fintype m] [Fintype n] [RCLike 𝕜]

scoped instance normedAddCommGroup : NormedAddCommGroup (Matrix m n 𝕜) where
  __ := Matrix.frobeniusNormedAddCommGroup
  toUniformSpace :=
    { (Matrix.frobeniusNormedAddCommGroup :
          NormedAddCommGroup (Matrix m n 𝕜)).toMetricSpace.toUniformSpace with
      toTopologicalSpace := inferInstance }

scoped instance normedSpace [NormedField R] [NormedSpace R 𝕜] :
    NormedSpace R (Matrix m n 𝕜) :=
  Matrix.frobeniusNormedSpace

scoped instance normedStarGroup : NormedStarGroup (Matrix m m 𝕜) :=
  Matrix.frobenius_normedStarGroup

variable [DecidableEq m]

scoped instance normedRing : NormedRing (Matrix m m 𝕜) where
  __ := Matrix.frobeniusNormedRing
  toMetricSpace := normedAddCommGroup.toMetricSpace

scoped instance normedAlgebra [NormedField R] [NormedAlgebra R 𝕜] :
    NormedAlgebra R (Matrix m m 𝕜) :=
  Matrix.frobeniusNormedAlgebra

end OAI.Analysis.Langlands.Frobenius
