module

public import OAI.NumberTheory.BirchSwinnertonDyer.BSD.P6.Three89.Comparison
import OAI.NumberTheory.BirchSwinnertonDyer.BSD.P6.Interpolation.Calibration

/-!
# Calibrating F₀ and F₁ and then the conductor-389 curve
-/

set_option autoImplicit false

namespace OAI.NumberTheory.BirchSwinnertonDyer.BSD.P6.Three89

open Common Interpolation
open scoped ComplexOrder

/-- Calibration of F₀ and F₁. -/
public theorem calibration : Goal F0 ∧ Goal F1 :=
  calibrate _ _ coupled

/-- Quotient comparison and application. -/
public theorem via_quotient : Goal E :=
  double_comparison.goal calibration.2 calibration.1 calibration.2

end OAI.NumberTheory.BirchSwinnertonDyer.BSD.P6.Three89
