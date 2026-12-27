module
public import OAI.NumberTheory.BirchSwinnertonDyer.BSD.Common.Sch.LoomSpec
import OAI.NumberTheory.BirchSwinnertonDyer.BSD.Common.Sch.LoomImpl

namespace OAI.NumberTheory.BirchSwinnertonDyer.BSD.Common.Sch

public theorem loom : LoomTheorem := by
  exact loomImpl

end OAI.NumberTheory.BirchSwinnertonDyer.BSD.Common.Sch
