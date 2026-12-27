module
public import OAI.NumberTheory.BirchSwinnertonDyer.BSD.Common.EC.LuffImpl
import all OAI.NumberTheory.BirchSwinnertonDyer.BSD.Common.EC.Luff
public import OAI.NumberTheory.BirchSwinnertonDyer.BSD.Common.EC.Luff

namespace OAI.NumberTheory.BirchSwinnertonDyer.BSD.Common.EC

public theorem luff_eq (E : EC ℚ) : E.luff = E.luffImpl := by
  rfl

end OAI.NumberTheory.BirchSwinnertonDyer.BSD.Common.EC
