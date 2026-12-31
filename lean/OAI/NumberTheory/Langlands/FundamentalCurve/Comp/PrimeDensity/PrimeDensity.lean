module

public import OAI.NumberTheory.Langlands.FundamentalCurve.Comp.ComponentPrimeDensity
import OAI.NumberTheory.Langlands.FundamentalCurve.Comp.PrimeDensityProof
import OAI.NumberTheory.Langlands.FundamentalCurve.HaveRestoration.Restoration

/-! Split law closure. -/

namespace OAI.NumberTheory.Langlands.FundamentalCurve.Comp

public theorem PrimeDensity.proved : PrimeDensity := by
  exact @primeDensity HaveRestoration.proved

end OAI.NumberTheory.Langlands.FundamentalCurve.Comp
