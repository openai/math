module

public import OAI.MathematicalPhysics.VacuumCollapse.StableAttractors.Packet.BurstCP

/-!
# Slot forcing

Special forcing assembled from traveling packets (CP acceleration class).
It can be handled as part of a gentle correction, not paying the ordinary
acceleration cost. See Interior.Slots (`InjectSpec`) and Interior.SpecialDef
for the cheap response estimates.
-/

namespace OAI.MathematicalPhysics.VacuumCollapse.StableAttractors.Ep

set_option autoImplicit false

@[expose] public section
noncomputable section

variable [Epoch]

/-- Very near the axis, covering the packet readings. -/
def nearSlot (x : ℋ (X 4)) : Prop :=
  K.Bd (-0.1 * z) (X.tail (chartInv x) - Cyl.focus)

/-- Envelope used to test slot forcing. -/
def slotWeight (γ : ℋ ℝ) (c : ℝ) : ℋ (ℝ → ℝ) :=
  fun t => Real.exp (γ * t) * K.val ^ c

/-- Slot forcing at given price. Exact, before paying for errors. -/
abbrev Slot (γ : ℋ ℝ) (c : ℝ) (f : ℋ ER.TenF) :=
  Packet.CP (slotWeight γ c) f

end
end

end OAI.MathematicalPhysics.VacuumCollapse.StableAttractors.Ep
