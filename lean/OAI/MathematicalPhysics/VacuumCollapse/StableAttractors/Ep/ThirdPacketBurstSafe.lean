module

public import OAI.MathematicalPhysics.VacuumCollapse.StableAttractors.Ep.ThirdPacketBurstSafety
public import OAI.MathematicalPhysics.VacuumCollapse.StableAttractors.Ep.ThirdTuneMessage
public import OAI.MathematicalPhysics.VacuumCollapse.StableAttractors.Wedge.Coords
import all OAI.MathematicalPhysics.VacuumCollapse.StableAttractors.Ep.ThirdPacketBurstSafety -- internal
import OAI.MathematicalPhysics.VacuumCollapse.StableAttractors.Ep.ThirdPacketBurstDrawerAPI

-- internal

/-!
# Support reserve facts

See `Safety`. Here we cover the slow messages themselves, even before
tuning the knob in the uncut construction. The reservation also covers
the packet cages, see `Lane`.
-/

namespace OAI.MathematicalPhysics.VacuumCollapse.StableAttractors.Ep

set_option autoImplicit false

public section
noncomputable section

@[expose] section

/-- Slow message within the space reservation. -/
def SafeMail [Epoch] [Cur] (m : Source.Profile) : Prop :=
  ∀ x ∈ tsupport m,
    ‖x‖ ≤ safety ∧ safety⁻¹ ≤ ‖X.tail x‖ ∧ |x 0| ≤ safety * Wedge.rho rates (X.tail x)

structure MailSafe [Epoch] : Prop where
  station : Ev (SafeMail station.profile)
  readMail : Ev (∀ k, SafeMail (readMail k))
  msgOn : Ev (∀ k, SafeMail (msgOn k))

end

theorem mailSafe : Usually MailSafe := /-impl-/ by
  apply Usually.mono drawer_sound
  intro _ hd
  obtain ⟨h1, h23⟩ := Ev.and_iff.mp hd.safe
  obtain ⟨h2, h3⟩ := Ev.and_iff.mp h23
  exact ⟨h1, h2, h3⟩

end
end

end OAI.MathematicalPhysics.VacuumCollapse.StableAttractors.Ep
