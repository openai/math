module

public import OAI.NumberTheory.BirchSwinnertonDyer.BSD.P8.Quintic.Fiber.Ceiling
public import OAI.NumberTheory.BirchSwinnertonDyer.BSD.P6.Three89.Curves
import OAI.NumberTheory.BirchSwinnertonDyer.BSD.P8.Quintic.Fiber.PriorImpl

namespace OAI.NumberTheory.BirchSwinnertonDyer.BSD.P8.Quintic.Fiber
open Common P6.Three89

/-- No new points and no torsion. Via twisted nonvanishing and reciprocity,
prior to using the BSD formula. -/
public theorem calm : Calm F1.toAV := by
  exact calmImpl

end OAI.NumberTheory.BirchSwinnertonDyer.BSD.P8.Quintic.Fiber
