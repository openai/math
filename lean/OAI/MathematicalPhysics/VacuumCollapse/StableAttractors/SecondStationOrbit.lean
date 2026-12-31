module
public import OAI.MathematicalPhysics.VacuumCollapse.StableAttractors.Station.SecondStation
public import OAI.MathematicalPhysics.VacuumCollapse.StableAttractors.Aug.Play

/-!
# The interior augmentation data of a station
-/

namespace OAI.MathematicalPhysics.VacuumCollapse.StableAttractors

set_option autoImplicit false

@[expose] public section
noncomputable section

/-- Augmentation stage on the whole interior cylinder. -/
def Background.stage (b : Background) : Aug.Stage where
  D := Cyl.tube 1
  L := b.L
  par := b.par .inner

/-- The augmented orbit on the interior. -/
def Station.orbit {c : Source.Config} (S : Station c) : Aug.Play c where
  toStage := S.stage
  feed := (S.v, S.profile, 0)
  path := (S.g .inner, S.slots)

end
end

end OAI.MathematicalPhysics.VacuumCollapse.StableAttractors
