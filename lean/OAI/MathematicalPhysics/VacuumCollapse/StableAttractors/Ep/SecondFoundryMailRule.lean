module

public import OAI.MathematicalPhysics.VacuumCollapse.StableAttractors.Ep.SecondFoundryInstalled
public import OAI.MathematicalPhysics.VacuumCollapse.StableAttractors.SecondStationOrbit
public import OAI.MathematicalPhysics.VacuumCollapse.StableAttractors.Aug.Play.LinOrbit
public import OAI.MathematicalPhysics.VacuumCollapse.StableAttractors.Ep.ThirdTuneKnob
public import OAI.MathematicalPhysics.VacuumCollapse.StableAttractors.Packet.BurstPost

/-!
# Choice of gate columns after placement
-/

namespace OAI.MathematicalPhysics.VacuumCollapse.StableAttractors.Ep

set_option autoImplicit false

@[expose] public section
noncomputable section

variable [Epoch]

/-- "Sorter" specification for arbitrary gate locations x. Linear choice
of profile input such that the periodic linear response delivers exactly
the requested gate readings (first variation here: `Gate.readVar`).
Subpower cost even for primitives of any requested depth (LeanMail). -/
structure MailRule (x : ℋ (GateAddr → X 4)) (f : ℋ (ReadKnob → Source.Profile)) : Prop where
  linear : Ev (IsLinearMap ℝ f)
  valid : Ev (∀ k, Source.Valid (f k))
  mail : ∀ k : ℋ ReadKnob, Ev (‖k‖ ≤ 1) → Packet.LeanMail (f k)
  reads : Ev (∀ k y, station.orbit.LinOrbit (.ofProfile (f k)) y →
    ∀ a, Gate.readVar gateD (station.G .inner) (ER.tensor y.g) (x a) = k a)

/-- Selected rule. -/
def sorter (x : ℋ (GateAddr → X 4)) : ℋ (ReadKnob → Source.Profile) :=
  @Classical.epsilon (ℋ (ReadKnob → Source.Profile)) _ (MailRule x)

end
end

end OAI.MathematicalPhysics.VacuumCollapse.StableAttractors.Ep
