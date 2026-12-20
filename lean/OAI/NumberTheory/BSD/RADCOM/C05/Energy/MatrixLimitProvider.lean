module
public import OAI.NumberTheory.BSD.RADCOM.C05.Energy.MatrixLimitService
import OAI.NumberTheory.BSD.RADCOM.C05.Energy.MatrixLimit

namespace OAI.NumberTheory.BSD.RADCOM.Deg

public theorem matrixLimitService : MatrixLimitService where
  vRelax C _ _ _ h := ⟨_, (h.limit C).relax⟩

end OAI.NumberTheory.BSD.RADCOM.Deg
