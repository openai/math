module

public import OAI.MathematicalPhysics.VacuumCollapse.StableAttractors.CalcBasic

/-!
# Optional: align normed-space instances

Speed tweak for modules heavy in CAt/pd etc. on Pi/Prod.

Make normed-space-related instance terms more uniform. Specifically,
`SeminormedAddCommGroup` reached preferentially via `NormedAddCommGroup`,
and prefer this route also in the type of instances like
`NormedSpace ℝ (Fin 4 → ℝ)`. Avoids resolving some large definitional
diamonds when using calculus over `ℝ`, especially in concrete spaces.

This doesn't work invariably; measure and decide. Best used consistently
in a family of closely related modules. The usual hazards of changing
instance paths apply (e.g., `simp`/defeq mismatches under low transparency).
Assumes canonical instances. If using large Pi/Prod instances, consider
`set_option synthInstance.maxSize 512` or similar.
-/

@[expose] public section
noncomputable section

namespace OAI.MathematicalPhysics.VacuumCollapse.StableAttractors.Accelerate

set_option autoImplicit false

attribute [scoped instance 2000]
  NormedAddCommGroup.toSeminormedAddCommGroup
  NormedAddCommGroup.toNorm

scoped instance (priority := 2000) real : NormedAddCommGroup ℝ := inferInstance
scoped instance (priority := 2000) realSpace : NormedSpace ℝ ℝ := inferInstance

scoped instance (priority := 2000) piSpace {ι : Type*} [Fintype ι]
    {E : ι → Type*} [∀ i, NormedAddCommGroup (E i)] [∀ i, NormedSpace ℝ (E i)] :
    NormedSpace ℝ (∀ i, E i) :=
  inferInstance

scoped instance (priority := 2000) prodSpace {E F : Type*}
    [NormedAddCommGroup E] [NormedAddCommGroup F]
    [NormedSpace ℝ E] [NormedSpace ℝ F] :
    NormedSpace ℝ (E × F) :=
  inferInstance

-- Alias to match instance paths used in `pd` etc.

scoped instance piAxes {ι : Type} [Fintype ι] [DecidableEq ι] :
    Axes (ι → ℝ) ι :=
  inferInstance

end OAI.MathematicalPhysics.VacuumCollapse.StableAttractors.Accelerate
