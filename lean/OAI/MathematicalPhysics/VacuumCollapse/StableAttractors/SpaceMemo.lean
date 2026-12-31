module

public import Mathlib.Analysis.Normed.Module.Basic
public import Mathlib.LinearAlgebra.FiniteDimensional.Defs

/-!
# Performance helper: memoization of finite dimensional normed spaces

The `memo_space` macro caches finite
dimensionality, and selects a path through the normed add-comm-group
diamond as in smooth calculus. This can speed up proofs involving
products and function spaces, by avoiding redundant typeclass synthesis
or expensive checks of definitional equality. Especially useful when
the component types are themselves nontrivial and bundled behind
different abbreviations.

Opening the scope to use the macro also activates some generic shortcuts
for finite dimensionality on real normed spaces.

Use only on spaces with canonical instances. Declare in a dedicated
namespace for optional activation with `open scoped`. Use in exposed
sections. Example:

```
abbrev Panels (n : ℕ) := X (n+1) × (Fin n → X n) -- or other finite dimensional type

namespace Quick
open scoped SpaceMemo
variable (n : ℕ)
memo_space (X n)
memo_space (Panels n)
end Quick

open scoped Quick
```

Benchmark before adopting!
-/

public section

namespace OAI.MathematicalPhysics.VacuumCollapse.StableAttractors.SpaceMemo

/- Prefer the path through the normed structure when assembling finite
dimensionality over Prod/Pi. This even speeds up the cache declarations
themselves -- the alternative can bottom out in comparing instances of
the algebraic structures on every component of a nested product.
These two shortcuts have lower priority than the specific caches. -/

abbrev FD (E : Type) [NormedAddCommGroup E] [NormedSpace ℝ E] :=
  FiniteDimensional ℝ E

scoped instance (priority := 1500) fdProd {E F : Type}
    [NormedAddCommGroup E] [NormedSpace ℝ E] [FD E]
    [NormedAddCommGroup F] [NormedSpace ℝ F] [FD F] :
    FD (E × F) := by infer_instance

scoped instance (priority := 1500) fdFun {ι E : Type}
    [Fintype ι] [NormedAddCommGroup E] [NormedSpace ℝ E] [FD E] :
    FD (ι → E) := by infer_instance

/-- Shortcut instances to speed up typeclass synthesis and defeq. -/
scoped macro "memo_space " t:term : command => `(
  @[reducible] scoped instance (priority := 2000) : NormedAddCommGroup $t := by infer_instance
  @[reducible] scoped instance (priority := 2000) : SeminormedAddCommGroup $t :=
    NormedAddCommGroup.toSeminormedAddCommGroup
  @[reducible] scoped instance (priority := 2000) : NormedSpace ℝ $t := by infer_instance
  @[reducible] scoped instance (priority := 2000) : AddCommGroup $t :=
    NormedAddCommGroup.toAddCommGroup
  @[reducible] scoped instance (priority := 2000) : AddCommMonoid $t :=
    AddCommGroup.toAddCommMonoid
  @[reducible] scoped instance (priority := 2000) : PseudoMetricSpace $t :=
    SeminormedAddCommGroup.toPseudoMetricSpace
  @[reducible] scoped instance (priority := 2000) : UniformSpace $t :=
    PseudoMetricSpace.toUniformSpace
  @[reducible] scoped instance (priority := 2000) : TopologicalSpace $t :=
    UniformSpace.toTopologicalSpace
  @[reducible] scoped instance (priority := 2000) : Module ℝ $t := NormedSpace.toModule
  @[reducible] scoped instance (priority := 2000) : Norm $t := NormedAddCommGroup.toNorm
  scoped instance (priority := 2000) : FiniteDimensional ℝ $t := by infer_instance
)

end OAI.MathematicalPhysics.VacuumCollapse.StableAttractors.SpaceMemo
