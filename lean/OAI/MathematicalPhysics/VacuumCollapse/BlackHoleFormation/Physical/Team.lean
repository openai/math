module

public import OAI.MathematicalPhysics.VacuumCollapse.BlackHoleFormation.Physical.Deck.LawContact
public import OAI.MathematicalPhysics.VacuumCollapse.BlackHoleFormation.Physical.PhysicalTeam

/-!
# From Scenario to contact address
-/

public section

namespace OAI.MathematicalPhysics.VacuumCollapse.BlackHoleFormation.Physical.Team

set_option autoImplicit false

class LocatedAPI : Prop where
  located (t : Team) : t.OK → ∀ y ∈ t.disk,
    let c := t.get (t.plan.C y, y)
    c.deck.AtContact c.d
      (fun q => c.s.rear (t.a.c.h.cyl q))
      (t.a.b.addr t.a.f.G (t.plan.address t.run y))

end OAI.MathematicalPhysics.VacuumCollapse.BlackHoleFormation.Physical.Team
