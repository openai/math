module
public import OAI.NumberTheory.BirchSwinnertonDyer.BSD.P6.SampleFrames.PanelValue
public import OAI.NumberTheory.BirchSwinnertonDyer.BSD.P4.Session
import all OAI.NumberTheory.BirchSwinnertonDyer.BSD.P6.SampleSeed.Result
public import OAI.NumberTheory.BirchSwinnertonDyer.BSD.P6.SampleSeed.Result

/-!
# Accessor: displacement class from the sample frame
-/

namespace OAI.NumberTheory.BirchSwinnertonDyer.BSD.P6.SampleSeed

open P4

public theorem charge_eq [HighOn] (Y : SampleSeed) (B : Basin) (n : ℕ) :
    Y.charge B n = (SampleFrames.panel B.pool Y n).frame.val := by
  rfl

end OAI.NumberTheory.BirchSwinnertonDyer.BSD.P6.SampleSeed
