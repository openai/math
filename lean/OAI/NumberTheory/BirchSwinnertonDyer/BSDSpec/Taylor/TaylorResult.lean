module
public import OAI.NumberTheory.BirchSwinnertonDyer.BSDSpec.Taylor.TaylorConductor
import OAI.NumberTheory.BirchSwinnertonDyer.BSD.Common.EC.API
import OAI.NumberTheory.BirchSwinnertonDyer.BSDSpec.Taylor.Assembly
import OAI.NumberTheory.BirchSwinnertonDyer.BSDSpec.Taylor.Certificate
import OAI.NumberTheory.BirchSwinnertonDyer.BSD.Common.EC.BySample

/-! # Taylor endpoints -/

public section

namespace OAI.NumberTheory.BirchSwinnertonDyer.BSDSpec.Taylor

theorem result : Result := by
  exact @assembly BSD.Common.EC.halfPlane BSD.Common.EC.by_sample

theorem conductor_result : ConductorResult := by
  exact certificate result

end OAI.NumberTheory.BirchSwinnertonDyer.BSDSpec.Taylor
