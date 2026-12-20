module
public import OAI.NumberTheory.HeckeWeil.T.Defs
import OAI.NumberTheory.HeckeWeil.T.Prices
import OAI.NumberTheory.HeckeWeil.Flats.Proof

/-!
# Unconditional arithmetic prices
-/

namespace OAI.NumberTheory.HeckeWeil.T

/-- Arithmetic prices in every dimension at least two. -/
public theorem arithmetic : ArithmeticPrices :=
  letI := Flats.api
  TargetAPI.arithmeticPrices

/-- Prices with extended coefficients. -/
public theorem extended : BigArithmeticPrices :=
  letI := Flats.api
  TargetAPI.bigArithmeticPrices

end OAI.NumberTheory.HeckeWeil.T

namespace OAI.NumberTheory.HeckeWeil

/-- Arithmetic tensor prices. -/
public theorem arithmeticPrices : T.ArithmeticPrices := T.arithmetic

/-- Extended version. -/
public theorem bigArithmeticPrices : T.BigArithmeticPrices := T.extended

end OAI.NumberTheory.HeckeWeil
