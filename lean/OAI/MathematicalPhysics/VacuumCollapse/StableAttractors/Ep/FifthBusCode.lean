module

public import OAI.MathematicalPhysics.VacuumCollapse.StableAttractors.FifthProfile
public import OAI.MathematicalPhysics.VacuumCollapse.StableAttractors.Fifth.Bus.BusReply
import OAI.MathematicalPhysics.VacuumCollapse.StableAttractors.FifthResetControl

-- internal

/-!
# Readings and templates for feedback storage

Slot scalar encoding into both-sign memory and drive traces in **external**
units of price `WBus`. The templates are stationary and fundamental,
positive side sent as `z • tpl`, negative by reality. Memory has a
decoder, on positive side. Templates are available before programming
the controller. See Bus.1 and Bus.5.
-/

public section
noncomputable section

namespace OAI.MathematicalPhysics.VacuumCollapse.StableAttractors.Ep

set_option autoImplicit false

open Fifth

/-- Positive fundamental harmonic of the unit packet. -/
def busTpl [Epoch] : ℋ (Bus.Out → Profile) := /-impl-/
  fun o =>
    if o ∈ Bus.targets then
      (Bus.Cable.restore o).line.transfer 0 0 (Bus.Stream.tail o).reset.tpl
    else 0

/-- Decode memory. -/
def busRead [Epoch] : ℋ (FIndex → HTrace → ℂ) := /-impl-/
  fun i f =>
    let r := (Bus.Stream.head (.inl i)).reset
    r.read (f 1) / r.read (busTpl (.inl i))

/-- Encode scalar. -/
@[expose] def busPack [Epoch] : ℋ (Bus.Out → ℂ → HTrace) :=
  fun o z =>
    let p := pulse 1 (z • busTpl o)
    p + p.flip

end OAI.MathematicalPhysics.VacuumCollapse.StableAttractors.Ep
