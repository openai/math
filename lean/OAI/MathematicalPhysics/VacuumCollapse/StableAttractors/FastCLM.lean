module

public import OAI.MathematicalPhysics.VacuumCollapse.StableAttractors.Accelerate

/-!
# Optional: align instance paths (CLM-heavy code)

Extension of `Accelerate`.

For code with especially nested continuous linear maps (real
spaces). Also used more generally to align topological-space and
module instances with the normed-space path.

This scope more aggressively prefers paths through the structures
typically used in polymorphic calculus. The CLM instances memoize
common results and help consistency in their arguments.

Opt in if it helps (test!); same caveats as for `Accelerate` (assumes
canonical instances; changes instance paths, so can affect unification,
simp matching, etc.). Not intended particularly to combine with `FastAdditive`.
-/

@[expose] public section
noncomputable section

namespace OAI.MathematicalPhysics.VacuumCollapse.StableAttractors.FastCLM

set_option autoImplicit false

open scoped Accelerate

attribute [scoped instance 2000]
  NormedAddCommGroup.toAddCommGroup AddCommGroup.toAddCommMonoid
  SeminormedAddCommGroup.toPseudoMetricSpace
  PseudoMetricSpace.toUniformSpace UniformSpace.toTopologicalSpace

@[reducible] scoped instance (priority := 2000) realModule {E : Type*}
    [NormedAddCommGroup E] [NormedSpace ℝ E] :
    Module ℝ E := NormedSpace.toModule

variable {E F : Type*}
  [NormedAddCommGroup E] [NormedAddCommGroup F]
  [NormedSpace ℝ E] [NormedSpace ℝ F]

scoped instance (priority := 2000) clmGroup : NormedAddCommGroup (E →L[ℝ] F) := inferInstance
scoped instance (priority := 2000) clmSpace : NormedSpace ℝ (E →L[ℝ] F) := inferInstance

end OAI.MathematicalPhysics.VacuumCollapse.StableAttractors.FastCLM
