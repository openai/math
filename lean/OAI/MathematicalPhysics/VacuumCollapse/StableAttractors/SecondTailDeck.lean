module

public import OAI.MathematicalPhysics.VacuumCollapse.StableAttractors.Station.SecondStationGood
public import OAI.MathematicalPhysics.VacuumCollapse.StableAttractors.Tail.Frame
public import OAI.MathematicalPhysics.VacuumCollapse.StableAttractors.ThirdWedgeForge

/-!
# A wedge deck

Use `Station.deckPlay` in `History`. Condition of having a *thicker*
nest is purely to give ambient smoothness at points of the punctured
boundary, with the actual station values (as opposed to a canonical
extension). This will let us avoid extension-compatibility overhead
in the geometric constructions.
-/

namespace OAI.MathematicalPhysics.VacuumCollapse.StableAttractors

set_option autoImplicit false

@[expose] public section

section
namespace Tail

open Set Wedge

/-- Comparable thicker drum, strictly bigger off-axis. -/
structure Thicker (D E : Drum) : Prop where
  same : D.o = E.o ∧ D.b = E.b ∧ D.lower = E.lower
  upper : D.upper ≤ E.upper
  tail : D.tail ≤ E.tail
  strict : D.wedge ∩ D.punct ⊆ interior E.wedge

end Tail
end

namespace Station

open Wedge Tail

variable {c : Source.Config}

/-- A station and drum in position to apply wedge regularity. -/
structure Deck (s : Station c) (D : Drum) : Prop where
  good : s.Good
  nest : s.Nest D
  fits : FitsLow D s.profile
  thicker : ∃ E, Thicker D E ∧ s.Nest E

end Station

end

end OAI.MathematicalPhysics.VacuumCollapse.StableAttractors
