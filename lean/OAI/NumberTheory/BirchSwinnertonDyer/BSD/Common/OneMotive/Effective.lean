module

public import OAI.NumberTheory.BirchSwinnertonDyer.BSD.P4.Coeff.Local
public import OAI.NumberTheory.BirchSwinnertonDyer.BSD.Common.Coefficient
public import OAI.NumberTheory.BirchSwinnertonDyer.BSD.Common.GS.SemiAV

import OAI.NumberTheory.BirchSwinnertonDyer.BSD.Common.Control


namespace OAI.NumberTheory.BirchSwinnertonDyer

public theorem BSD.Common.OneMotive.cof_effective {Y : GS ℚ} [Y.IsSplitSemiAV]
    {a : Shape} (M : OneMotive Y a) : M.cof.Effective := by
  exact M.cof_effectiveImpl

end OAI.NumberTheory.BirchSwinnertonDyer
