module

public import Mathlib.Analysis.Normed.Module.Multilinear.Basic
public import Mathlib.Analysis.Matrix.Normed
public import OAI.MathematicalPhysics.VacuumCollapse.Extensions.Matrix

/-!
# Optional instance shortcuts for calculus on normed spaces

Synthesizing e.g. `NormedSpace ℝ (E × F)` can cost considerable elaboration time.
In particular, that class has an implicit argument of type
`SeminormedAddCommGroup (E × F)`. When matching an instance against the search goal,
reconciling those implicit arguments can involve expensive unification across diamonds.

In calculus we often have a **normed** additive group, and the implicit argument
is projected from that structure (e.g. as required by `ContDiffAt`). Here we prioritize
that instance path, and provide shortcuts (reducible aliases of instances) that take
normed groups as inputs and use the same path. This can also avoid some search subgoals
(e.g. to synthesize structures on continuous linear maps).

This aims to save build time for calculus-heavy parts of the project; like other changes to
instance priorities it need not work well in all contexts. In particular:

* It might make synthesis **slower** in some files. Use mainly where the spaces in question
  are built from normed groups as above.
* As usual, use only with canonical instances throughout (expected diamonds should commute).
* It can affect paths to instances (including dependence on section variables); check
  signatures, as usual.

An additional opt-in scope, `FastInstances.Normed`, is for use **together with**
`FastInstances`. It is more aggressive: prioritize also getting e.g. `Module ℝ E`
and `AddCommGroup E` from the normed space structure when possible. This is for contexts
where we usually have that structure anyway. Careful: it can create extra dependencies.
For example, in a section with `[Fintype ι]`, a definition relying on `AddCommGroup (ι → ℝ)`
can now end up taking `[Fintype ι]` as an argument, even though there is an instance that
doesn't need it.
-/

namespace OAI.MathematicalPhysics.VacuumCollapse.SmoothBranching.FastInstances

set_option autoImplicit false

@[expose] public section

noncomputable section

section

attribute [scoped instance 1001] NormedAddCommGroup.toSeminormedAddCommGroup

variable (E F : Type*) [NormedAddCommGroup E] [NormedSpace ℝ E]
    [NormedAddCommGroup F] [NormedSpace ℝ F] (ι : Type*) [Fintype ι]

@[reducible] scoped instance (priority := 1001) nsReal :
    NormedSpace ℝ ℝ := by infer_instance

@[reducible] scoped instance (priority := 1001) nsProd :
    NormedSpace ℝ (E × F) := by infer_instance

@[reducible] scoped instance (priority := 1001) nsPi :
    NormedSpace ℝ (ι → E) := by infer_instance

@[reducible] scoped instance (priority := 1001) normedCLM :
    NormedAddCommGroup (E →L[ℝ] F) := by infer_instance

@[reducible] scoped instance (priority := 1001) nsCLM :
    NormedSpace ℝ (E →L[ℝ] F) := by infer_instance

@[reducible] scoped instance (priority := 1001) normedCMM :
    NormedAddCommGroup (ContinuousMultilinearMap ℝ (fun _ : ι => E) F) := by infer_instance

@[reducible] scoped instance (priority := 1001) nsCMM :
    NormedSpace ℝ (ContinuousMultilinearMap ℝ (fun _ : ι => E) F) := by infer_instance

namespace Elementwise

open scoped Matrix.Norms.Elementwise

@[reducible] scoped instance (priority := 1001) nsMatrix (κ : Type*) [Fintype κ] :
    NormedSpace ℝ (Matrix ι κ E) := by infer_instance

end Elementwise

end

namespace Normed

variable (E : Type*) [NormedAddCommGroup E]

attribute [scoped instance 1001] NormedAddCommGroup.toAddCommGroup

@[reducible] scoped instance (priority := 1001) : AddCommMonoid E := by infer_instance

-- Normal priority: aim to retain type-specific paths here.

@[reducible] scoped instance : PseudoMetricSpace E := by infer_instance

scoped instance (priority := 1001) : IsTopologicalAddGroup E := by infer_instance
scoped instance (priority := 1001) : ContinuousAdd E := by infer_instance
scoped instance (priority := 1001) : ContinuousSub E := by infer_instance
scoped instance (priority := 1001) : ContinuousNeg E := by infer_instance

variable [NormedSpace ℝ E]

@[reducible] scoped instance (priority := 1001) : Module ℝ E := by infer_instance
@[reducible] scoped instance (priority := 1001) : SMul ℝ E := by infer_instance

scoped instance (priority := 1001) : IsBoundedSMul ℝ E := by infer_instance
scoped instance (priority := 1001) : ContinuousSMul ℝ E := by infer_instance
scoped instance (priority := 1001) : IsScalarTower ℝ ℝ E := by infer_instance
scoped instance (priority := 1001) : SMulCommClass ℝ ℝ E := by infer_instance

end Normed

end
end

end OAI.MathematicalPhysics.VacuumCollapse.SmoothBranching.FastInstances
