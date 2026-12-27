module
public import OAI.NumberTheory.BirchSwinnertonDyer.BSD.P4.OpenPort.Good
public import OAI.NumberTheory.BirchSwinnertonDyer.BSD.P4.Rock
import OAI.NumberTheory.BirchSwinnertonDyer.BSD.P4.Shore.Air

/-! # Cutoff property for the arithmetic stars -/

namespace OAI.NumberTheory.BirchSwinnertonDyer

public theorem BSD.P4.Context.good_buoy (C : BSD.P4.Context)
    (Y : BSD.P4.Primary) (a : C.Coast) :
    BSD.P4.OpenPort.Good (C.buoy Y a).toShore := by
  exact (C.breezy_buoy Y a).good

end OAI.NumberTheory.BirchSwinnertonDyer
