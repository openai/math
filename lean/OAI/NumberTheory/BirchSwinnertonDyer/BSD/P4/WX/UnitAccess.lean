module

public import OAI.NumberTheory.BirchSwinnertonDyer.BSD.P4.WX.UnitImpl
import all OAI.NumberTheory.BirchSwinnertonDyer.BSD.P4.WX.SpectatorUnit
public import OAI.NumberTheory.BirchSwinnertonDyer.BSD.P4.WX.SpectatorUnit

public section

namespace OAI.NumberTheory.BirchSwinnertonDyer.BSD.P4.WX
variable {C : Context} (W : WX C) (g : Glass C.R)

lemma unitRep_eq : W.unitRep g = UnitImpl.rep W g := by
  rfl

end OAI.NumberTheory.BirchSwinnertonDyer.BSD.P4.WX
