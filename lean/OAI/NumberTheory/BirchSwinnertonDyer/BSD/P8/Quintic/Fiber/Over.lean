module

public import OAI.NumberTheory.BirchSwinnertonDyer.BSD.P8.Quintic.Fiber.Global
public import OAI.NumberTheory.BirchSwinnertonDyer.Conversion
public import OAI.NumberTheory.BirchSwinnertonDyer.BSDSpec.Quintic.QuinticOver
import OAI.NumberTheory.BirchSwinnertonDyer.BSD.P8.Quintic.Fiber.OverImpl

namespace OAI.NumberTheory.BirchSwinnertonDyer.BSD.P8.Quintic.Fiber
open Common P6.Three89

/-- BSD data over the quintic. -/
public theorem quinticOver [NumberField H] :
    BSDSpec.Quintic.Over H F1.spec F1.period (F1.pairing R R) := by
  exact quinticOverImpl

end OAI.NumberTheory.BirchSwinnertonDyer.BSD.P8.Quintic.Fiber
