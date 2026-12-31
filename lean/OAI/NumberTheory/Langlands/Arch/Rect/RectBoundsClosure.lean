module

public import OAI.NumberTheory.Langlands.Arch.Rect.Quant
import OAI.NumberTheory.Langlands.Arch.Rect.Bounds
import OAI.NumberTheory.Langlands.Arch.VecFourier
import OAI.NumberTheory.Langlands.MGL.IwasawaWeightClosure

/-!
# Rectangular kernel estimates (closure)
-/

public section

namespace OAI.NumberTheory.Langlands.Arch.Rect

theorem bounds : Bounds := by
  exact @bounds_proof vecFourier MGL.iwasawaWeightIntegrable

theorem hasEstimates : HasEstimates := bounds.toHasEstimates

end OAI.NumberTheory.Langlands.Arch.Rect
