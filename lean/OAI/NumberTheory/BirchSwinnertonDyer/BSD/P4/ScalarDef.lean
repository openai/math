module
public import OAI.NumberTheory.BirchSwinnertonDyer.BSD.P4.Scan
public import OAI.NumberTheory.BirchSwinnertonDyer.BSD.P2.Realization.Frame
public import OAI.NumberTheory.BirchSwinnertonDyer.BSD.P4.Sense.X

@[expose] public section
noncomputable section

namespace OAI.NumberTheory.BirchSwinnertonDyer.BSD.P4

open _root_.CategoryTheory CategoryTheory Limits SharedCat P2 Log

variable {α I : Type} [Finite I]

/-- The integral scalar sheaf, interpreting axis names physically. -/
abbrev Plain (R : Realization) [R.World] (b : Budget α) (B : α → AxBlock ℝ I) :
    Room R B (.ord b I) :=
  R.frame.fmat b (fun i => ((B i).map phy).ord)

variable [LinearOrder I]

/-- Sensor tests for scalar. -/
abbrev Sonde.ScalarTest {R : Realization} [R.World] {b : Budget α} {B : α → AxBlock ℝ I}
    (s : Sonde R b B) :=
  Txn (Obj.change s.change) (s.tw (.ord b I)) (Plain R b B) (s.sense.X 1)

end OAI.NumberTheory.BirchSwinnertonDyer.BSD.P4
