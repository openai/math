module

public import OAI.NumberTheory.BirchSwinnertonDyer.BSD.P6.POend.Middle.Inscription
import OAI.NumberTheory.BirchSwinnertonDyer.BSD.P6.POend.Middle.Delivery
import OAI.NumberTheory.BirchSwinnertonDyer.BSD.P6.POend.Press.Printing

/-! # Construction of Post -/

namespace OAI.NumberTheory.BirchSwinnertonDyer.BSD.P6.POend.Middle

public theorem engrave : Inscription := by
  exact deliver Press.printing

end OAI.NumberTheory.BirchSwinnertonDyer.BSD.P6.POend.Middle
