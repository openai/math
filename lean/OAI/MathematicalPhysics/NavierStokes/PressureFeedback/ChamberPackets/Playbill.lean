module

public import OAI.MathematicalPhysics.NavierStokes.HarmonicTransfer.Slot
public import OAI.MathematicalPhysics.NavierStokes.StableCascade.PhysicalCascade.Stamp
public import OAI.MathematicalPhysics.NavierStokes.PressureFeedback.ChamberPackets.Scenery
public import OAI.MathematicalPhysics.NavierStokes.PressureFeedback.ChamberPackets.Cargo.FramesForCargoTransport
public import OAI.MathematicalPhysics.NavierStokes.PressureFeedback.ChamberPackets.Cargo.Seat
public import OAI.MathematicalPhysics.NavierStokes.PressureFeedback.ChamberPackets.VX.Column
public import OAI.MathematicalPhysics.NavierStokes.VorticityPreparation.LayerGeneration.View
import OAI.MathematicalPhysics.NavierStokes.PressureFeedback.Relay.LeafOps

/-!
# Aligning nominal geometry

Clock agreement; interfaces for placing geometry in the cargo workspace
and for using the warm-entry lens. The pipeline carries these credentials from
inventory to actual scenery.
-/

open OAI.Analysis.AsymptoticField.SeparatedParameters
open OAI.MathematicalPhysics.NavierStokes.HarmonicTransfer
open OAI.MathematicalPhysics.NavierStokes.Restart
open OAI.MathematicalPhysics.NavierStokes.StableCascade
open OAI.MathematicalPhysics.NavierStokes.VorticityPreparation
open scoped OAI.Analysis.AsymptoticField.Hyperfinite OAI.Analysis.NormEstimates
open scoped OAI.Analysis.VectorCalculus

namespace OAI.MathematicalPhysics.NavierStokes

@[expose] public noncomputable section

namespace PressureFeedback.ChamberPackets

open Analysis.AsymptoticField LayerGeneration VX

/-! ## Agreement of the nominal clock with the schedules -/

namespace ReelClock

open Cadence BufferedCylinder

variable [Scale] [Params] [ReelClock]

class Scheduled [Day] [Hall] [Encore] [Act] : Prop where
  entrance : ent = t2.gate nodeF
  finish : fin = Slot.last

class Fixed [Premiere] : Prop where
  entrance : a = fun i => (Premiere.program i).f
  finish : b = PhysicalCascade.lastTime

end ReelClock

/-! ## Col alignment
-/

namespace Inventory

variable [Params] [Scale] [Inventory]

/-- Inventory compatible with cargo seats. -/
class Backs [ReelClock] [Relay.Helm] [Theater] : Prop where
  marked : Cargo.Marked Theater.scene s y l
  enter : Theater.scene.enter = ReelClock.ent
  stop : Theater.scene.g.stop = ReelClock.fin

/-- The affine sampling chart is in a quiet region, or reads the lane axis. -/
class Lined [Ticket] : Prop where
  freq (j) : s.K j = FinalInsertion.Master.freq j
  lane (x) : s.C x ≤ 0.4 →
    (|l.origin x 0 - 4 * Ticket.w| ≤ 0.9 * Ticket.w ∧
      |l.origin x 1| ≤ 0.9 * Ticket.w) ∨
    (s.W (x 2) ≤ -0.4 ∧
      l.frame (x 2) 0 = s.axis (s.lane (x 2)))

/-- Stove compatibility through its hand-off, including the path reading
for the lens samples and locker locations. -/
class Passage [ReelClock] [View] [Spotlight] : Prop where
  burns : Entry.Burns View.S Spotlight.fire
  path (p) : s.C p ≤ 0.4 →
    Entry.Path View.S Spotlight.fire (y.Y (ReelClock.ent, p, 0)) (l.sample p)
  locker {x} : x ∈ Spotlight.locker →
    ∃ p, (s.A p ≤ -0.4 ∨ s.B p ≤ -0.4) ∧ y.Y (ReelClock.ent, p, 0) = x

namespace Backs

open Theater ReelClock Set

variable [ReelClock] [Relay.Helm] [Theater] [Backs]

lemma span_eq : scene.showtime.span = span := by
  change Icc scene.enter scene.g.stop = _
  rw [enter, stop]

open scoped FastCol in
lemma actual_phase {t : 𝓡} (ht : t ∈ span) {x : AsymptoticVector3}
    (hx : x ∈ scene.g.W) (β : VR.Ang) :
    scene.actual.Y (t, x, scene.g.phase x + β) = y.Y (t, x, β) ∧
    scene.actual.F (t, x, scene.g.phase x + β) = y.F (t, x, β) := by
  obtain ⟨b, hp⟩ := marked.placed
  rw [← span_eq] at ht
  exact hp t (scene.showtime.span_subset_sea b ht) x hx β

end Backs

end Inventory

/-! ## After upgrade and alignment -/

namespace Scenery

open IV

variable [Params] [Scale] [Scenery]

abbrev launch (i) := (f i).launch

/-- Raw release is seated. -/
class Stalls [Relay.Helm] [Theater] : Prop where
  seats : Cargo.Seats Theater.scene c f

/-- Input for converting all visits to launch data. Also describes how
to locate carried lockers in the active sectors. -/
class Playbill [Width] [FourierSynthesis.Machine] [Cache] [Premiere] [View] [Spotlight] : Prop where
  scene : ∃ lens, Entry.Scene c Cache.p Premiere.program FourierSynthesis.Machine.spectrum
    View.S Spotlight.fire lens launch
  active {y} : y ∈ Spotlight.locker →
    ∃ Y, VRep Y y ∧ (Ev i, Y i ∈ (c i).e '' ((c i).A 0 ∪ (c i).B 0))

end Scenery

end PressureFeedback.ChamberPackets

end

end OAI.MathematicalPhysics.NavierStokes
