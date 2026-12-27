module
public import OAI.NumberTheory.BirchSwinnertonDyer.BSDSpec.P5.P5
import OAI.NumberTheory.BirchSwinnertonDyer.BSDSpec.P5.Bridge
import OAI.NumberTheory.BirchSwinnertonDyer.BSD.P5.Full

public section

namespace OAI.NumberTheory.BirchSwinnertonDyer.BSDSpec.P5

open BSD.P5

/-- Absolute comparison (direct proof). -/
theorem absolute_thm : Absolute := by
  refine absolute_of_global fun A => ?_
  exact ⟨exists_global_nf A,positive_branch A⟩

end OAI.NumberTheory.BirchSwinnertonDyer.BSDSpec.P5
