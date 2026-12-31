module
public import OAI.MathematicalPhysics.VacuumCollapse.StableAttractors.Ep.SecondCfg
public import OAI.MathematicalPhysics.VacuumCollapse.StableAttractors.SecondStationOrbit
public import OAI.MathematicalPhysics.VacuumCollapse.StableAttractors.Background.SecondEGood
public import OAI.MathematicalPhysics.VacuumCollapse.StableAttractors.Aug.Equations

/-!
# Station predicates

For stocking we want `Good` and `Stable`. On the way, we want
`Good` and `Enhanced` and `Controlled`.
-/

namespace OAI.MathematicalPhysics.VacuumCollapse.StableAttractors.Station

set_option autoImplicit false
@[expose] public section
noncomputable section

variable {c : Source.Config}

/-- A station satisfying the field equations with the geometric,
auxiliary stability, and regularity requirements. The higher regularity
of the remainders and the exterior field follow by a posteriori estimates. -/
structure Good (S : Station c) : Prop where
  bg : S.toBackground.Good c
  post : S.Post
  smooth : S.RegPar ⊤
  tracks : Source.Tracks S.mark S.frame
  profile : Source.Valid S.profile
  solves : S.orbit.Solves
  data : S.orbit.HasData (Aug.work c) 0

/-- Extra conditions, notably interior gauge stability. -/
abbrev Enhanced (S : Station c) := S.toBackground.Enhanced

/-- Linearized augmented periodic problem: jump control by profile variations. -/
abbrev Controlled (S : Station c) := S.orbit.Controlled

/-- No nondecaying multipliers in the augmented problem (rates and pulse fixed). -/
abbrev Stable (S : Station c) := S.orbit.Stable

end
end

end OAI.MathematicalPhysics.VacuumCollapse.StableAttractors.Station
