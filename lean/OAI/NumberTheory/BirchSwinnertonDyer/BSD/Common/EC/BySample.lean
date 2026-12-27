module

public import OAI.NumberTheory.BirchSwinnertonDyer.BSD.Common.EC.Order
public import OAI.NumberTheory.BirchSwinnertonDyer.BSD.Common.AV.B
import OAI.NumberTheory.BirchSwinnertonDyer.BSD.P6.Interpolation.Finish

public section

namespace OAI.NumberTheory.BirchSwinnertonDyer.BSD.Common.EC

theorem by_sample (E : EC ℚ) : E.analyticRank = E.rank ∧ E.leadingCoeff = E.B := by
  exact ⟨(P6.Interpolation.bsd_two E).1, (P6.Interpolation.bsd_two E).coeff⟩

end OAI.NumberTheory.BirchSwinnertonDyer.BSD.Common.EC
