module
public import OAI.NumberTheory.BSD.C02.Boreal.API
import OAI.NumberTheory.BSD.C02.Boreal.Cross
import OAI.NumberTheory.HeckeWeil.AR.Transverse
import OAI.NumberTheory.HeckeWeil.AR.RescaleCost
import OAI.NumberTheory.HeckeWeil.AR.ScoreProof
import OAI.NumberTheory.HeckeWeil.AR.Recognition
import OAI.NumberTheory.HeckeWeil.G.ResetProof

/-!
# Discharge Boreal
-/

namespace OAI.NumberTheory.BSD.C02

open HeckeWeil G AR

attribute [local instance] strikeAPI displAPI cutAPI recognitionAPI scoreAPI
  transverseAPI rescaleAPI resetAPI

public theorem borealAPI : BorealAPI := Boreal.cross

end OAI.NumberTheory.BSD.C02
