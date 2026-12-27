module
public import OAI.NumberTheory.BirchSwinnertonDyer.BSD.Common.EC.Base


public section

namespace OAI.NumberTheory.BirchSwinnertonDyer.BSD.Common.EC

class HalfPlane : Prop where
  nonzero (E : EC ℚ) {s : ℂ} : 1 < s.re → E.entireL s ≠ 0

end OAI.NumberTheory.BirchSwinnertonDyer.BSD.Common.EC
