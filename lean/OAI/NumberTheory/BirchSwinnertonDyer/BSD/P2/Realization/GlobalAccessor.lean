module
public import OAI.NumberTheory.BirchSwinnertonDyer.BSD.GlobalImpl
import all OAI.NumberTheory.BirchSwinnertonDyer.BSD.P2.Realization.Global
public import OAI.NumberTheory.BirchSwinnertonDyer.BSD.P2.Realization.Global

namespace OAI.NumberTheory.BirchSwinnertonDyer.BSD.P2.Realization

public theorem ops_eq (R : Realization) [R.World] : R.ops = GlobalImpl.raw R := by
  rfl

end OAI.NumberTheory.BirchSwinnertonDyer.BSD.P2.Realization
