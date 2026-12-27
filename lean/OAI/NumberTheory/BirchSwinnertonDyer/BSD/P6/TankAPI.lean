module
public import OAI.NumberTheory.BirchSwinnertonDyer.BSD.P6.Tank.Effect
import OAI.NumberTheory.BirchSwinnertonDyer.BSD.P6.Impl


@[expose] public section

noncomputable section

set_option autoImplicit false

namespace OAI.NumberTheory.BirchSwinnertonDyer.BSD.P6

/-- On typical disks, all cohomology of the analytic paired
recurrence vanishes in germ realization (all invariant
subquotients, all precision ultrafilters). And a measure
of quadratic growth controls the total length in each disk;
even a global finite range of degrees suffices. -/
theorem typical_acyclic : ∃ k, ∀ B S hs X, Tank.Effect k B S hs X := by
  exact Tank.run

end OAI.NumberTheory.BirchSwinnertonDyer.BSD.P6
