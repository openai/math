module
public import OAI.NumberTheory.BirchSwinnertonDyer.BSD.Common.Sch.LoomSpec
import OAI.NumberTheory.BirchSwinnertonDyer.BSD.Common.Loom.Thread
import OAI.NumberTheory.BirchSwinnertonDyer.BSD.Common.Loom.Clopen

namespace OAI.NumberTheory.BirchSwinnertonDyer.BSD.Common.Sch

public theorem loomImpl : LoomTheorem where
  root := Loom.root
  idem := Loom.clopen
  unit hf := have := Loom.finite_func hf; Loom.power_unit

end OAI.NumberTheory.BirchSwinnertonDyer.BSD.Common.Sch
