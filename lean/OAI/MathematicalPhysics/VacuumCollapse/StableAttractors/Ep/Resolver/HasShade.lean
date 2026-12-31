module
public import OAI.MathematicalPhysics.VacuumCollapse.StableAttractors.Ep.Resolver.ThirdPacketResolution
public import OAI.MathematicalPhysics.VacuumCollapse.StableAttractors.Ep.ThirdPacketNomClip
public import OAI.MathematicalPhysics.VacuumCollapse.StableAttractors.Fourth.Opt.Profile

/-!
# Shape of the clean variation field

For use in EDrop. These are raw fields, before narrowing.
A clean response supports a variant `b` for estimating the coefficients
of the dropped equation. By removing the direct pulse response, we
keep a soft cap in the time direction even on the deep shells.
-/

namespace OAI.MathematicalPhysics.VacuumCollapse.StableAttractors.Ep.Resolver

set_option autoImplicit false

@[expose] public section
noncomputable section

open ER Fourth.I

variable [Epoch]

/-- Shape at charge c. -/
def HasShade (c : ℝ) (x : ℋ XState) : Prop :=
  ∃ b B host : ℋ TenF,
    Packet.CPDisp (slotWeight 0 c) (x.h - b) ∧
    Shade c b B ∧
    spliceV.Band root (2*p) c b ∧
    Fourth.Opt.Profile (K.val ^ c) host b

end
end

end OAI.MathematicalPhysics.VacuumCollapse.StableAttractors.Ep.Resolver
