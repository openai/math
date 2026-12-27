module
public import OAI.NumberTheory.BirchSwinnertonDyer.BSD.P4.Weft.Static
import OAI.NumberTheory.BirchSwinnertonDyer.BSD.P5.Delta.Stand


namespace OAI.NumberTheory.BirchSwinnertonDyer.BSD.P4.Weft

open P5.Delta

public theorem static (s : Setting) : ReadsSteps s ∧ Nonempty (Static s) := by
  exact P5.Delta.fullStatic s

end OAI.NumberTheory.BirchSwinnertonDyer.BSD.P4.Weft
