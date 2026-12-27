module

import all OAI.NumberTheory.BirchSwinnertonDyer.BSD.P3.Raw.Rotate
public import OAI.NumberTheory.BirchSwinnertonDyer.BSD.P3.Raw.Engine
public import OAI.NumberTheory.BirchSwinnertonDyer.BSD.P3.Raw.Rotate

/-!
# Motor accessor
-/

public section

namespace OAI.NumberTheory.BirchSwinnertonDyer.BSD.P3.Raw

theorem motor_eq (C : P4.Context) : motor C = engine C := by
  exact (sealedMotor C).property

end OAI.NumberTheory.BirchSwinnertonDyer.BSD.P3.Raw
