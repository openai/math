module

public import OAI.NumberTheory.Langlands.FundamentalCurve.ActiveFrame

import OAI.NumberTheory.Langlands.FundamentalCurve.Active
import OAI.NumberTheory.Langlands.FundamentalCurve.WindowCore.WindowClosureCore

namespace OAI.NumberTheory.Langlands.FundamentalCurve

public theorem ActiveWindowCore.proved : ActiveWindowCore := by
  exact @ActiveWindowCore.mk ActiveTapeAPI.proved WindowCore.proved

end OAI.NumberTheory.Langlands.FundamentalCurve
