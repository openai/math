module

public import OAI.NumberTheory.Langlands.FundamentalCurve.Entangle.Raw
import OAI.NumberTheory.Langlands.FundamentalCurve.Entangle.EntangleAPI.Closure
import OAI.NumberTheory.Langlands.FundamentalCurve.Entangle.EnergyTheory.EnergyClosure
import OAI.NumberTheory.Langlands.FundamentalCurve.Gap.GapTheory.Closure

public section
namespace OAI.NumberTheory.Langlands.FundamentalCurve.Entangle

theorem EntangleAPI.closure : EntangleAPI := by
  exact @EntangleAPI.proved EnergyTheory.proved Gap.GapTheory.proved

end OAI.NumberTheory.Langlands.FundamentalCurve.Entangle
