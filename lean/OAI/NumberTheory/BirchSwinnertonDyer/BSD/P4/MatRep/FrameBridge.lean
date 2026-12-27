module

public import OAI.NumberTheory.BirchSwinnertonDyer.BSD.P4.FrameModel
import all OAI.NumberTheory.BirchSwinnertonDyer.BSD.P4.MatRep.Frame
public import OAI.NumberTheory.BirchSwinnertonDyer.BSD.P4.MatRep.Frame

/-! Accessor: definition of frames. -/

public section

namespace OAI.NumberTheory.BirchSwinnertonDyer.BSD.P4.MatRep

open Disk

variable {p : Nat.Primes} {ι : Type} [Fintype ι] [DecidableEq ι]

theorem isFrame_iff (X : LocalRep p ι) (j : ℤ) (B : MIso ι ι (Mer p)) :
    X.IsFrame j B ↔ X.FrameTests j B := by
  rfl

end OAI.NumberTheory.BirchSwinnertonDyer.BSD.P4.MatRep
