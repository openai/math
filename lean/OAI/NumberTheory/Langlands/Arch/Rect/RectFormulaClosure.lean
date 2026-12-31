module

public import OAI.NumberTheory.Langlands.Arch.Rect.RectFormula
import OAI.NumberTheory.Langlands.Arch.Rect.Formulas
import OAI.NumberTheory.Langlands.Arch.VecFourier

/-!
# Rectangular kernel formulas (closure)
-/

public section

namespace OAI.NumberTheory.Langlands.Arch.Rect

theorem hasFormulas : HasFormulas := by
  exact @formulas_proof vecFourier

end OAI.NumberTheory.Langlands.Arch.Rect
