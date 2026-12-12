module

public import OAI.AlgebraicGeometry.ZilberPink.FlagGeneration.GrowthBounds.Affine

public section
noncomputable section

namespace OAI.AlgebraicGeometry.ZilberPink.FlagGeneration.GrowthBounds

open Polynomial

variable {A : Type*} [CommRing A] [HeightBound A] [Algebra ℚ A] [BoundedScalars A]

instance : BoundedScalars A[X] where
  rat := by
    apply Cheap.intro; start_ticket; intro r x h
    rw [IsScalarTower.algebraMap_apply ℚ A]
    change WithinBound _ (C _) _
    exact WithinBound.ofFinsupp (WithinBound.amSingle .fixed (BoundedScalars.rat.run h))

end OAI.AlgebraicGeometry.ZilberPink.FlagGeneration.GrowthBounds
