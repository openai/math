module

public import OAI.MathematicalPhysics.VacuumCollapse.StableAttractors.Diff.GeoTensorDiff

/-!
# Closed one-forms for `Diff`

Own module to keep a light import like `Diff`, without introducing
a second meaning of `IsClosed` there.
-/

@[expose] public section

namespace OAI.MathematicalPhysics.VacuumCollapse.StableAttractors.Diff

set_option autoImplicit false

/-- Closed one-form. -/
def IsClosed {ι R : Type} [CommRing R] (D : Diff ι R) (k : ι → R) : Prop :=
  ∀ i j, D i (k j) = D j (k i)

end OAI.MathematicalPhysics.VacuumCollapse.StableAttractors.Diff
