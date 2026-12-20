module
public import OAI.NumberTheory.HeckeWeil.T.FeeAPI
public import OAI.NumberTheory.HeckeWeil.T.GetsAPI
public import OAI.NumberTheory.HeckeWeil.T.ScoreAPI
public import OAI.NumberTheory.HeckeWeil.T.WidthAPI
public import OAI.NumberTheory.HeckeWeil.T.ReductionAPI

@[expose] public noncomputable section

namespace OAI.NumberTheory.HeckeWeil.T

/-- Both headline theorems about prices. -/
class TargetAPI : Prop where
  arithmeticPrices : ArithmeticPrices
  bigArithmeticPrices : BigArithmeticPrices

/-- Interface for use by applications; see `api`. -/
class API : Prop extends TargetAPI, SystemAPI, WidthAPI, ScoreAPI, GetsAPI, VolAPI, StripAPI,
    ReductionAPI, FeeAPI

end OAI.NumberTheory.HeckeWeil.T
