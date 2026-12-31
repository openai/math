module

public import OAI.NumberTheory.Langlands.FundamentalCurve.DisplacementAPI
public import OAI.NumberTheory.Langlands.FundamentalCurve.BraidFee
import OAI.NumberTheory.Langlands.FundamentalCurve.Disp.Flight

public section

namespace OAI.NumberTheory.Langlands.FundamentalCurve

theorem HaveBraidFee.proved : HaveBraidFee := by
  exact Disp.fees

theorem HaveDisplacement.proved : HaveDisplacement := by
  exact Disp.displacement

end OAI.NumberTheory.Langlands.FundamentalCurve
