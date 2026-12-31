module

public import OAI.MathematicalPhysics.VacuumCollapse.SmoothBranching.ADS.WallBoundaryRecentre

/-!
# Returning to a Cauchy slice

Every physical point is chronologically related through physical points
to the slice (or is on the slice).
-/

namespace OAI.MathematicalPhysics.VacuumCollapse.SmoothBranching.ADS.Wall

set_option autoImplicit false

public section

class MeetAPI : Prop where
  meet_past {M : Mfd 4} {W : Wall M} {U : Set M} {σ : V 3 → M} {x : M}
    (h : W.Whole U σ) (hx : x ∈ interior U ∩ W.h.past U (σ '' disk)) :
    ∃ z ∈ interior disk, x = σ z ∨
      W.g.Chron (interior U ∩ W.h.past U (σ '' disk)) x (σ z)
  meet_future {M : Mfd 4} {W : Wall M} {U : Set M} {σ : V 3 → M} {x : M}
    (h : W.Whole U σ) (hx : x ∈ interior U ∩ W.h.future U (σ '' disk)) :
    ∃ z ∈ interior disk, x = σ z ∨
      W.g.Chron (interior U ∩ W.h.future U (σ '' disk)) (σ z) x

namespace Whole
export MeetAPI (meet_past meet_future)
end Whole

end

end OAI.MathematicalPhysics.VacuumCollapse.SmoothBranching.ADS.Wall
