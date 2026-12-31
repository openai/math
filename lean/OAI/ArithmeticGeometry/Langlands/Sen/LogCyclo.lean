module

public import OAI.ArithmeticGeometry.Langlands.Sen.TateAPI
public import OAI.ArithmeticGeometry.Langlands.Sen.UnitLog

/-!
# Cyclotomic logarithm
-/

public noncomputable section

namespace OAI.ArithmeticGeometry.Langlands.Sen

open NumberTheory.Langlands RingTheory.Langlands

variable {p : ℕ} [Fact p.Prime]

@[simp]
lemma logCyclo_one : logCyclo (1 : Gp p) = 0 := by simp [logCyclo]

lemma logCyclo_mul (g h : Gp p) : logCyclo (g * h) = logCyclo g + logCyclo h := by
  simp only [logCyclo, map_mul, unitLog_mul]

lemma logCyclo_of_near {g : Gp p} (hg : ‖cycloQ ℚ_[p] p g - 1‖ < 1) :
    logCyclo g = pLog (cycloQ ℚ_[p] p g) :=
  unitLog_of_near hg

lemma continuous_logCyclo : Continuous (logCyclo (p := p)) :=
  continuous_unitLog.comp (cyclo ℚ_[p] p).continuous

end OAI.ArithmeticGeometry.Langlands.Sen
