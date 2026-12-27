module

public import OAI.NumberTheory.BirchSwinnertonDyer.BSD.Motor
import OAI.NumberTheory.BirchSwinnertonDyer.BSD.P3.Raw.Engine

/-!
# Choice of motor

Import `OAI.NumberTheory.BirchSwinnertonDyer.BSD.P3.Raw.RawTurn` to access the description (implementation).
-/

public section

namespace OAI.NumberTheory.BirchSwinnertonDyer.BSD.P3.Raw

noncomputable def motor (C : P4.Context) : Motor C := by
  exact (sealedMotor C).val

end OAI.NumberTheory.BirchSwinnertonDyer.BSD.P3.Raw
