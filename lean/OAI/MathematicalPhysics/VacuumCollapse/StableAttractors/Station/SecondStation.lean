module
public import OAI.MathematicalPhysics.VacuumCollapse.StableAttractors.SecondEBackground
public import OAI.MathematicalPhysics.VacuumCollapse.StableAttractors.Source.Slots

/-!
# Station data

A programmed station consists of background data
(in particular a metric on both cylinders) plus interior augmentation data.
No conditions imposed here. In the target paper a stocked station will be
one which is good and stable.
-/

namespace OAI.MathematicalPhysics.VacuumCollapse.StableAttractors

set_option autoImplicit false

@[expose] public section
noncomputable section

structure Station (c : Source.Config) extends Background where
  /-- Primitive of the comoving pulse. -/
  profile : Source.Profile
  /-- Alignment and wave slots in interior time. -/
  slots : ℝ → Source.Slots c

namespace Station

variable {c : Source.Config}

abbrev frame (S : Station c) (t : ℝ) : Source.Frame c := (S.slots t).1

/-- Repetition with all settings tiled and a new pulse giving the exact
same periodized program. -/
def tile (S : Station c) (n : ℕ) : Station c where
  toBackground := S.toBackground.tile n
  profile := Source.copies c S.v S.L n S.profile
  slots := S.slots

end Station

end
end

end OAI.MathematicalPhysics.VacuumCollapse.StableAttractors
