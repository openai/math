module
public import OAI.NumberTheory.BirchSwinnertonDyer.BSD.P4.OpenPort.Good
public import OAI.NumberTheory.BirchSwinnertonDyer.BSD.P4.BasinLane
import OAI.NumberTheory.BirchSwinnertonDyer.BSD.P4.Shore.Air

/-! # Cutoff property at endpoints -/

namespace OAI.NumberTheory.BirchSwinnertonDyer.BSD.P4.Basin

public theorem good_hub (B : Basin) (D : Design) (Y : Primary) (n : ℤ) :
    OpenPort.Good (B.hub D Y n).toShore := by
  exact (B.breezy_hub D Y n).good

public theorem good_lane (B : Basin) (Y : Primary) (n : ℤ) :
    OpenPort.Good (B.lane Y n) :=
  B.good_hub ..

end OAI.NumberTheory.BirchSwinnertonDyer.BSD.P4.Basin
