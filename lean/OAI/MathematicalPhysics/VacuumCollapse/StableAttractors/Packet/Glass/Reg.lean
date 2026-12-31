module
public import OAI.MathematicalPhysics.VacuumCollapse.StableAttractors.Packet.BranchDefs
import OAI.MathematicalPhysics.VacuumCollapse.StableAttractors.Packet.PolarCalc

-- internal

/-!
# Polarization in Weyl symbol of back action

One-lemma facade, to expose the result via BranchAPI without
reexporting PolarCalc and its dependencies. See PolarCalc for the
proof and other facts on the space of `pol` matrices.
-/

namespace OAI.MathematicalPhysics.VacuumCollapse.StableAttractors.Packet.Glass.Reg

set_option autoImplicit false

public section

/-- Order-zero term on physical polarizations is a scalar plus
infinitesimal rotation. Cf. EPacket.Symbol's change-of-chart rule.
Purely pointwise algebra/geometry; don't need to identify a more
specific scalar or prove it's constant. -/
lemma sub_pol {g : Glass} {z : PS.Z4} (h : g.Reg z) (W : Change) :
    ∃ a ω : ℝ, g.sub W z = Glass.pol a ω := /-impl-/
  PolarCalc.sub_pol h W

end

end OAI.MathematicalPhysics.VacuumCollapse.StableAttractors.Packet.Glass.Reg
