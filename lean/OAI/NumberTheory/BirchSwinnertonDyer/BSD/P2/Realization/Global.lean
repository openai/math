module

public import OAI.NumberTheory.BirchSwinnertonDyer.BSD.P2.Realization.GlobalDefs
import OAI.NumberTheory.BirchSwinnertonDyer.BSD.GlobalImpl

/-!
# Global marker operators
-/

public section

namespace OAI.NumberTheory.BirchSwinnertonDyer.BSD.P2.Realization

open BSD.P3 Marker
open BSD.SharedCat Log

variable (R : Realization) [R.World]

/-- Markers acting on an ordinary unary wire. -/
noncomputable def ops : ∀ x, Ops Qbar (R.Operator x) := by
  exact GlobalImpl.raw R

theorem estimates : R.GlobalEstimates R.ops := by
  exact GlobalImpl.estimates R

theorem costs (x) : Costs (R.ops x) Motion.Admits := R.estimates.costs x

end OAI.NumberTheory.BirchSwinnertonDyer.BSD.P2.Realization
