module

public import OAI.NumberTheory.BirchSwinnertonDyer.BSD.P6.Three89.Curves
public import OAI.NumberTheory.BirchSwinnertonDyer.BSD.Common.EC.TwDefs
public import OAI.NumberTheory.BirchSwinnertonDyer.BSD.P8.Quintic.Roots
import OAI.NumberTheory.BirchSwinnertonDyer.BSD.P8.Quintic.Triple

public section

namespace OAI.NumberTheory.BirchSwinnertonDyer.BSD.P8.Quintic
open P6.Three89

/-- Nonvanishing of the four twisted central values, via
modular symbol calibration. -/
theorem twisted (j : Five) (hj : j ≠ 0) :
    F1.twS ∅ (fun q => psi j q.val) ≠ 0 := by
  exact triple.twisted j hj

end OAI.NumberTheory.BirchSwinnertonDyer.BSD.P8.Quintic
