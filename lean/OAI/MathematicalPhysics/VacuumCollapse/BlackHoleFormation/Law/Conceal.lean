module

public import OAI.MathematicalPhysics.VacuumCollapse.BlackHoleFormation.Physical.PhysicalTeam
public import OAI.MathematicalPhysics.VacuumCollapse.BlackHoleFormation.LawHeadline

/-!
# Both concealment measurements on a single team

Also returns bounded visible scalar on the hidden side for Part A.
-/

namespace OAI.MathematicalPhysics.VacuumCollapse.BlackHoleFormation.Law

set_option autoImplicit false

public section

open Physical

class ConcealAPI : Prop where
  result : ∃ D ∈ Backdrop.spinning, ∀ t : Team, t.OK → t.On D →
    t.exp.Law t.w.parameters t.l t.disk ∧
    ∀ z ∈ t.dom, t.exp.C z.2 < z.1 →
      let s := t.exp.sol z
      ∃ K : ℝ, ∀ x ∈ s.sky.visible, |s.g.kretsch x| ≤ K

end

end OAI.MathematicalPhysics.VacuumCollapse.BlackHoleFormation.Law
