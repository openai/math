module
public import OAI.NumberTheory.BirchSwinnertonDyer.BSD.ScalarImpl
import all OAI.NumberTheory.BirchSwinnertonDyer.BSD.P4.Sonde.Scalar
public import OAI.NumberTheory.BirchSwinnertonDyer.BSD.P4.Sonde.Scalar

namespace OAI.NumberTheory.BirchSwinnertonDyer.BSD.P4

open P2 Log

variable {R : Realization} [R.World]
variable {α I : Type} [Finite I] [LinearOrder I] {b : Budget α} {B : α → AxBlock ℝ I}
variable (s : Sonde R b B)

public lemma Sonde.scalarTest_eq : s.scalarTest = s.scalarTestImpl := by
  rfl

public lemma Sonde.pt_scalarTest (x : Pt (Plain R b B)) :
    s.scalarTest.pt x =
      s.sense.basePt (((R.refine s.p).senseTxn b (fun i => (B i).map phy) s.n s.i).pt x) := by
  rw [scalarTest_eq, pt_scalarTestImpl]

end OAI.NumberTheory.BirchSwinnertonDyer.BSD.P4
