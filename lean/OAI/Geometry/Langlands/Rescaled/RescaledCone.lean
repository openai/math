module

public import OAI.Geometry.Langlands.BTCone.ConeDefs
public import OAI.Geometry.Langlands.Rescaled.BTRescaled
public import OAI.Geometry.Langlands.Rescaled.CAT0Rescaled

/-!
# Rescaling preserves dilational BT
-/

public section

namespace OAI.Geometry.Langlands.Rescaled

open NumberTheory.Langlands

variable {c : PosReal} {X : Type*} [Lattice X] [Zero X] [MetricSpace X]

instance [BTCone X] : BTCone (Rescaled c X) where
  dilate_mono r _ _ h := by
    rw [le_def, val_dilate, val_dilate]
    exact BTCone.dilate_mono r (le_def.mp h)

end OAI.Geometry.Langlands.Rescaled
