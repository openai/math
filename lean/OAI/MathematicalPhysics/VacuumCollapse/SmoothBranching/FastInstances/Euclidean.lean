module

public import OAI.MathematicalPhysics.VacuumCollapse.SmoothBranching.FastInstances.FastInstances
public import Mathlib.Analysis.InnerProductSpace.PiL2

/-!
# More optional instance shortcuts (Euclidean CLMs)

In the stability / reversal arguments, evolution estimates use many
operators on a Euclidean space. Extend the aggressive shortcuts of
`FastInstances.Normed` to help keep down diamond costs,
e.g. in calculus with Euclidean space and with complex CLMs.

Optional: try

`open scoped FastInstances FastInstances.Normed FastInstances.Euclidean`

In particular:

* Affects all spaces; e.g. can introduce section variable dependencies!
* Here we also favor deriving `TopologicalSpace` from the normed space structure;
  if using matrices recall to watch for diamond issues
  (see that file and `sb_fix_matrix`).
* Context-dependent whether using these shortcuts is a net win.
-/

namespace OAI.MathematicalPhysics.VacuumCollapse.SmoothBranching.FastInstances.Euclidean

set_option autoImplicit false
@[expose] public section
noncomputable section
open scoped FastInstances Normed

section
variable (ι : Type*) [Fintype ι]

@[reducible] scoped instance (priority := 1200) :
    NormedAddCommGroup (EuclideanSpace ℝ ι) := by infer_instance

@[reducible] scoped instance (priority := 1200) :
    NormedSpace ℝ (EuclideanSpace ℝ ι) := by infer_instance

@[reducible] scoped instance (priority := 1200) :
    NormedAddCommGroup (EuclideanSpace ℂ ι) := by infer_instance

@[reducible] scoped instance (priority := 1200) :
    NormedSpace ℂ (EuclideanSpace ℂ ι) := by infer_instance

@[reducible] scoped instance (priority := 1200) :
    NormedSpace ℝ (EuclideanSpace ℂ ι) := by infer_instance
end

section
variable (E : Type*) [NormedAddCommGroup E]

@[reducible] scoped instance (priority := 1100) :
    TopologicalSpace E := by infer_instance

@[reducible] scoped instance (priority := 1100) :
    Norm E := by infer_instance

@[reducible] scoped instance (priority := 1100) [NormedSpace ℂ E] :
    Module ℂ E := by infer_instance
end

section
variable (E : Type*) (F : Type*) [NormedAddCommGroup E] [NormedAddCommGroup F]
    [NormedSpace ℂ E] [NormedSpace ℂ F]

@[reducible] scoped instance (priority := 1200) :
    NormedAddCommGroup (E →L[ℂ] F) := by infer_instance

@[reducible] scoped instance (priority := 1200) :
    NormedSpace ℂ (E →L[ℂ] F) := by infer_instance

@[reducible] scoped instance (priority := 1200) [NormedSpace ℝ F] [IsScalarTower ℝ ℂ F] :
    NormedSpace ℝ (E →L[ℂ] F) := by infer_instance
end

end
end

end OAI.MathematicalPhysics.VacuumCollapse.SmoothBranching.FastInstances.Euclidean
