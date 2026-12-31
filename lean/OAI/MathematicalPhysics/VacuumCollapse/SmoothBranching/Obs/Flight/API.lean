module

public import OAI.MathematicalPhysics.VacuumCollapse.SmoothBranching.WorldSignalStrip
public import OAI.MathematicalPhysics.VacuumCollapse.SmoothBranching.Obs.EGain.Base
public import OAI.MathematicalPhysics.VacuumCollapse.SmoothBranching.Obs.Signal
public import OAI.MathematicalPhysics.VacuumCollapse.SmoothBranching.ObsAJKit
public import OAI.MathematicalPhysics.VacuumCollapse.SmoothBranching.Obs.Flight.ExitAPI

/-!
# Flights of light through the chambers

Interface: the passage from an estimate on the long expanding-chamber
portion to a uniform law for readings on *all* first-arriving rays. Includes
the needed regularity and coverage guarantees on the family of measurements.
See “How a first ray acquires its frequency” and its use again in the
reflecting problem. In `fly`:
* `Tracker` holds on both emitting geodesics.
* `Use` provides hypotheses on reception, with the "sky" receivers labeled
  by angles, with a key assigning these angles to generator labels.
* `Costs` is the expanding-chamber estimate with profile given by `U W depth`.
-/

namespace OAI.MathematicalPhysics.VacuumCollapse.SmoothBranching.Obs.Flight

set_option autoImplicit false
@[expose] public section

open Filter World
open scoped Topology

class API : Prop where
  fly {w : Workspace} {p : Emitter.Profile} {r gi ge rp G F s}
    {γ : Bool → ℝ → Tangent w.N} {key sky U W depth}
    (shape : w.ShapeA r gi ge rp G F s)
    (sw : ∀ x ∈ w.I ∩ w.E, w.ec ∘ w.ic.symm =ᶠ[𝓝 (w.ic x)] switch)
    (disk : p.D = World.disk)
    (eng : Emitter.EngineI p gi true)
    (chat : Chatter gi ge p.P p.x G.toRadGraph)
    (tr : ∀ i, Tracker w p (w.preA G s ∩ w.P) (γ i))
    (use : ∀ i, Use w G s key sky (γ i))
    (costs : EGain.Costs ge G p.P U W depth)
    (calm : EGain.Calm ge p.P) :
    let B := w.preA G s
    let M := B ∩ w.P
    Listening w.g M w.h B (w.cylinder G s) sky γ ∧
    FlightData p.P (fun i => w.emitTime (γ i)) U W (fun θ => depth (key θ).val)
      (skyTrace w.h M B γ sky) (observers w.g M w.h B (w.cylinder G s) sky γ)

end

end OAI.MathematicalPhysics.VacuumCollapse.SmoothBranching.Obs.Flight
