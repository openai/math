module

public import OAI.NumberTheory.BirchSwinnertonDyer.BSD.P6.POend.Middle.Middle
import OAI.NumberTheory.BirchSwinnertonDyer.BSD.P6.POend.Middle.Read
import OAI.NumberTheory.BirchSwinnertonDyer.BSD.P6.POend.Middle.Engrave

/-! # The Middle Criteria -/

namespace OAI.NumberTheory.BirchSwinnertonDyer.BSD.P6.POend.Middle

/-- The statement is `OAI.NumberTheory.BirchSwinnertonDyer.BSD.P6.POend.Middle.Principle`. -/
public theorem principle : Principle := by
  exact read_inscription engrave

end OAI.NumberTheory.BirchSwinnertonDyer.BSD.P6.POend.Middle
