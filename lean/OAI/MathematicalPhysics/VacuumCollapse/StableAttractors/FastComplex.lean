module

public import OAI.MathematicalPhysics.VacuumCollapse.StableAttractors.CalcFastAdditive
public import Mathlib.Analysis.Matrix.Normed

/-!
# Optional: prefer a complex-to-real instance path

For files heavy in mixed real/complex normed-space algebra — particularly
where API lemmas in abstract complex spaces yield expressions using
real structure via restriction of scalars, and specializing to complex
vectors or matrices repeatedly hits expensive diamonds.

Only for use with **elementwise** norm on matrices (`Matrix.Norms.Elementwise`)
and usual instances. Assumes canonical structures. Measure before using,
consider downstream (tactic breakages, possible slowdowns). These aliases mainly

* let typeclass search construct complex instance terms with very few steps
  in common concrete cases;
* favor the restriction-of-scalars path particularly for the real instance
  of the *whole* vector or matrix space, matching complex algebra APIs.
-/

namespace OAI.MathematicalPhysics.VacuumCollapse.StableAttractors.FastComplex

set_option autoImplicit false
open scoped Accelerate FastAdditive

@[expose] public section
noncomputable section

open scoped Matrix.Norms.Elementwise

scoped instance (priority := 2000) scalar : NormedSpace ℂ ℂ := inferInstance

scoped instance (priority := 2000) vector {ι : Type} [Fintype ι] : NormedSpace ℂ (ι → ℂ) :=
  inferInstance

scoped instance (priority := 2000) matrix {ι κ : Type} [Fintype ι] [Fintype κ] :
    NormedSpace ℂ (Matrix ι κ ℂ) :=
  inferInstance

scoped instance (priority := 2500) scalarReal : NormedSpace ℝ ℂ :=
  NormedSpace.complexToReal

scoped instance (priority := 2500) vectorReal {ι : Type} [Fintype ι] : NormedSpace ℝ (ι → ℂ) :=
  NormedSpace.complexToReal

scoped instance (priority := 2500) matrixReal {ι κ : Type} [Fintype ι] [Fintype κ] :
    NormedSpace ℝ (Matrix ι κ ℂ) :=
  NormedSpace.complexToReal

end
end

end OAI.MathematicalPhysics.VacuumCollapse.StableAttractors.FastComplex
