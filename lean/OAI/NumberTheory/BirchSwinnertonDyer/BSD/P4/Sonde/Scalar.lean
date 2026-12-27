module
public import OAI.NumberTheory.BirchSwinnertonDyer.BSD.P4.ScalarDef
import OAI.NumberTheory.BirchSwinnertonDyer.BSD.ScalarImpl

namespace OAI.NumberTheory.BirchSwinnertonDyer.BSD.P4

open P2 Log

variable {R : Realization} [R.World]
variable {α I : Type} [Finite I] [LinearOrder I] {b : Budget α} {B : α → AxBlock ℝ I}

/-- The canonical scalar sensor transaction, via the agreement of scalar
and refined matrices followed by the base transaction of the sensor. -/
public noncomputable def Sonde.scalarTest (s : Sonde R b B) : s.ScalarTest := by
  exact s.scalarTestImpl

end OAI.NumberTheory.BirchSwinnertonDyer.BSD.P4
