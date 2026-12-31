module

public import OAI.MathematicalPhysics.VacuumCollapse.SmoothBranching.FastInstances.FastInstances
public import Mathlib.Topology.ContinuousMap.Compact

/-!
# Optional speeds for spectral estimates

Some of the calculations involve products, continuous maps and nested spaces
of continuous linear operators, over both the real and complex numbers. To
focus instance search on the normed structures:

`open scoped FastInstances FastInstances.Normed PRS.Spec.Tempo`

Optional; same caveats as `FastInstances` (can affect theorem dependencies and
paths to instances). Affects all spaces; in particular it prefers topology
from a normed additive group, so only use if the resulting instances are all
canonical (e.g. beware of topology diamonds with matrices). Similar effect to
`FastInstances.Euclidean`, here with extra shortcuts for continuous map spaces.
-/

namespace OAI.MathematicalPhysics.VacuumCollapse.SmoothBranching.PRS.Spec.Tempo

set_option autoImplicit false

@[expose] public section

noncomputable section

open scoped FastInstances FastInstances.Normed

variable (E F : Type*) [NormedAddCommGroup E] [NormedAddCommGroup F]

@[reducible] scoped instance (priority := 1100) : TopologicalSpace E := by infer_instance
@[reducible] scoped instance (priority := 1100) : Norm E := by infer_instance
@[reducible] scoped instance (priority := 1100) : Zero E := by infer_instance
@[reducible] scoped instance (priority := 1100) : Add E := by infer_instance
@[reducible] scoped instance (priority := 1100) : Sub E := by infer_instance
@[reducible] scoped instance (priority := 1100) : Neg E := by infer_instance

variable (K : Type*) [TopologicalSpace K] [CompactSpace K]

@[reducible] scoped instance (priority := 1100) :
    NormedAddCommGroup C(K,E) := by infer_instance
@[reducible] scoped instance (priority := 1100) [NormedSpace ℝ E] :
    NormedSpace ℝ C(K,E) := by infer_instance

variable [NormedSpace ℂ E] [NormedSpace ℂ F]

@[reducible] scoped instance (priority := 1100) : Module ℂ E := by infer_instance
@[reducible] scoped instance (priority := 1100) : SMul ℂ E := by infer_instance

@[reducible] scoped instance (priority := 1100) : NormedSpace ℂ ℂ := by infer_instance
@[reducible] scoped instance (priority := 1100) : NormedSpace ℝ ℂ := by infer_instance
@[reducible] scoped instance (priority := 1100) :
    NormedSpace ℂ (E × F) := by infer_instance
@[reducible] scoped instance (priority := 1100) :
    NormedSpace ℂ C(K,E) := by infer_instance
@[reducible] scoped instance (priority := 1100) :
    NormedAddCommGroup (E →L[ℂ] F) := by infer_instance
@[reducible] scoped instance (priority := 1100) :
    NormedSpace ℂ (E →L[ℂ] F) := by infer_instance
@[reducible] scoped instance (priority := 1100) [NormedSpace ℝ F] [IsScalarTower ℝ ℂ F] :
    NormedSpace ℝ (E →L[ℂ] F) := by infer_instance

scoped instance (priority := 1100) : ContinuousSMul ℂ E := by infer_instance
scoped instance (priority := 1100) : IsBoundedSMul ℂ E := by infer_instance

end
end

end OAI.MathematicalPhysics.VacuumCollapse.SmoothBranching.PRS.Spec.Tempo
