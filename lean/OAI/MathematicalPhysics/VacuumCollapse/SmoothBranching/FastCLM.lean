module

public import OAI.MathematicalPhysics.VacuumCollapse.SmoothBranching.FastInstances.FastInstances
public import Mathlib.Topology.Algebra.Module.FiniteDimension
import Mathlib.Util.TermReduce

/-!
# More optional instance shortcuts for continuous linear maps

`FastCLM` extends the approach of `FastInstances.Normed`, further prioritizing
certain instance paths through normed spaces. In particular continuous linear maps
have several implicit arguments (like `TopologicalSpace`) on which we want to avoid
expensive diamond unification.

As there, this can save build time in calculus and has the same caveats:

* Use only with canonical instances (including e.g. `Fintype (Fin n)`). Pay attention
  to possible extra dependencies. Intended for use with real normed spaces.
* Might slow down some files! For best results, test on representative code before
  using throughout a block of related files.
-/

namespace OAI.MathematicalPhysics.VacuumCollapse.SmoothBranching.FastCLM

set_option autoImplicit false

open scoped FastInstances FastInstances.Normed

@[expose] public section
noncomputable section

variable (E F : Type*) [NormedAddCommGroup E] [NormedAddCommGroup F]

@[reducible] scoped instance (priority := 1002) : TopologicalSpace E := delta% inferInstance

variable [NormedSpace ℝ E] [NormedSpace ℝ F]

@[reducible] scoped instance (priority := 1002) : NormedAddCommGroup (E →L[ℝ] F) :=
  delta% inferInstance

@[reducible] scoped instance (priority := 1002) : NormedSpace ℝ (E →L[ℝ] F) := delta% inferInstance

-- Shortcuts for generic lemmas like `map_add` and `add_apply`.

scoped instance (priority := 1002) : AddHomClass (E →L[ℝ] F) E F := delta% inferInstance

scoped instance (priority := 1002) : AddMonoidHomClass (E →L[ℝ] F) E F := delta% inferInstance

scoped instance (priority := 1002) : ZeroHomClass (E →L[ℝ] F) E F := delta% inferInstance

scoped instance (priority := 1002) : MulActionHomClass (E →L[ℝ] F) ℝ E F := delta% inferInstance

scoped instance (priority := 1002) : IsAddApply (E →L[ℝ] F) E F := delta% inferInstance

scoped instance (priority := 1002) : IsSubApply (E →L[ℝ] F) E F := delta% inferInstance

scoped instance (priority := 1002) : IsNegApply (E →L[ℝ] F) E F := delta% inferInstance

scoped instance (priority := 1002) : IsSMulApply ℝ (E →L[ℝ] F) E F := delta% inferInstance

variable [FiniteDimensional ℝ E] [FiniteDimensional ℝ F] (ι : Type*) [Fintype ι]

scoped instance (priority := 1002) : FiniteDimensional ℝ ℝ := delta% inferInstance

scoped instance (priority := 1002) : FiniteDimensional ℝ (ι → E) := delta% inferInstance

scoped instance (priority := 1002) : FiniteDimensional ℝ (E × F) := delta% inferInstance

scoped instance (priority := 1002) : FiniteDimensional ℝ (E →L[ℝ] F) := delta% inferInstance

-- Also shorten terms and save some search for these common special cases.

variable (n j : ℕ)

@[reducible] scoped instance (priority := 1002) : NormedAddCommGroup (Fin n → ℝ) :=
  delta% inferInstance

@[reducible] scoped instance (priority := 1002) : NormedSpace ℝ (Fin n → ℝ) := delta% inferInstance

@[reducible] scoped instance (priority := 1002) : NormedAddCommGroup (Fin n → Fin j → ℝ) :=
  delta% inferInstance

@[reducible] scoped instance (priority := 1002) : NormedSpace ℝ (Fin n → Fin j → ℝ) :=
  delta% inferInstance

end
end

end OAI.MathematicalPhysics.VacuumCollapse.SmoothBranching.FastCLM
