module

public import OAI.MathematicalPhysics.VacuumCollapse.StableAttractors.Aug.State
public import OAI.MathematicalPhysics.VacuumCollapse.StableAttractors.Aug.Input
public import OAI.MathematicalPhysics.VacuumCollapse.StableAttractors.CalcFastAdditive

/-!
# Memoized instances for augmented spectral spaces

`open scoped Aug.SpectralMemo`: a performance helper particularly
for calculations involving operators on `RealSpace`.

Like `Calc.SpaceMemo`, but smaller and without finite dimensionality.
Bundle some frequently used instance terms as high-priority instances to
speed up instance search / unification. Meant for spaces with canonical
instances; use consistently for related results if it helps; as usual test
downstream and watch out for syntactic mismatches in tactics like `simp`.
-/

namespace OAI.MathematicalPhysics.VacuumCollapse.StableAttractors.Aug.SpectralMemo

set_option autoImplicit false

@[expose] public section
noncomputable section

/-- Shortcut instances for normed space constructions. -/
scoped macro "memo_spectral_space " E:term : command => `(
  @[reducible] scoped instance (priority := 3000) : NormedAddCommGroup $E := inferInstance
  @[reducible] scoped instance (priority := 3000) : NormedSpace ℝ $E := inferInstance
  @[reducible] scoped instance (priority := 3000) : AddCommMonoid $E := inferInstance
  @[reducible] scoped instance (priority := 3000) : Module ℝ $E := inferInstance
  @[reducible] scoped instance (priority := 3000) : TopologicalSpace $E := inferInstance
)

variable (c : Source.Config) (k : ℝ)

memo_spectral_space ((level c).Space k)
@[reducible] scoped instance (priority := 3000) : NormedSpace ℂ ((level c).Space k) :=
  inferInstance
@[reducible] scoped instance (priority := 3000) : Module ℂ ((level c).Space k) := inferInstance

memo_spectral_space (((level c).reality k).real)

open scoped Accelerate FastAdditive
variable (n : ℕ) (B : Set (X 3)) (L : ℝ)
memo_spectral_space (Dose c B L × X n) -- `Param`

end
end

end OAI.MathematicalPhysics.VacuumCollapse.StableAttractors.Aug.SpectralMemo
