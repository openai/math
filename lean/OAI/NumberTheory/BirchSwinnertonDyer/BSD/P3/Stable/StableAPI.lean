module

public import OAI.NumberTheory.BirchSwinnertonDyer.BSD.P3.Stable.Output
public import OAI.NumberTheory.BirchSwinnertonDyer.BSD.P4.Size
import OAI.NumberTheory.BirchSwinnertonDyer.BSD.P3.Stable.Closing

/-!
# Stable range calculation
-/

public section

namespace OAI.NumberTheory.BirchSwinnertonDyer.BSD.P3.Stable

theorem output (C : P4.Context) : Output C := by
  exact output_proven C

end OAI.NumberTheory.BirchSwinnertonDyer.BSD.P3.Stable
