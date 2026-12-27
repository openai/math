module

public import OAI.NumberTheory.BirchSwinnertonDyer.BSD.P2.Realization.World
public import OAI.NumberTheory.BirchSwinnertonDyer.BSD.P2.CountDefs
import OAI.NumberTheory.BirchSwinnertonDyer.BSD.P2.Realization.WorldLink

public section

namespace OAI.NumberTheory.BirchSwinnertonDyer.BSD.P2.Realization

open Filter

variable (R : Realization) [R.World]

theorem jetFilter_le : R.jetFilter.toFilter ≤ atTop := by
  obtain ⟨u, _, e, _⟩ := R.linked; rw [e]; exact u.toFilter_le

@[expose]
def factorial : Factorial := ⟨R.jetFilter,R.jetFilter_le⟩

end OAI.NumberTheory.BirchSwinnertonDyer.BSD.P2.Realization
