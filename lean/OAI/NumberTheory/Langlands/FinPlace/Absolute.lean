module

public import OAI.NumberTheory.Langlands.FinPlace.Relative

import OAI.NumberTheory.Langlands.PlacesRational

/-!
# Comparison with relative indices over the rationals
-/

public section

namespace OAI.NumberTheory.Langlands.FinPlace

variable {K : Type} [Field K] [NumberField K] (v : FinPlace K)

theorem ramIdx_rat : v.ramIdx ℚ = v.absRamIdx := by
  simpa using absRamIdx_mul (w := v) (K := ℚ) rfl

theorem inertiaDeg_rat : v.inertiaDeg ℚ = v.resDeg := by
  simpa using resDeg_mul (w := v) (K := ℚ) rfl

end OAI.NumberTheory.Langlands.FinPlace
