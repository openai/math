module

public import OAI.MathematicalPhysics.VacuumCollapse.StableAttractors.Ep.ThirdRibbonTubeContract

/-!
# Photograph a trial leg back to the tail

A certificate at centered time zero. Host here is the *nominal* launch.
The factor `ρ` records momentum normalization. The certificate is
used to invert the aiming chart and design a basis change as part of
the calibration estimates (`Aim`, `Spin`).

See `PhotoAPI`.
-/

namespace OAI.MathematicalPhysics.VacuumCollapse.StableAttractors.Ep

set_option autoImplicit false

@[expose] public section
noncomputable section

open Ribbon Set

variable [Epoch]

namespace Plate

/-- Incident pose of trial leg in station. -/
def pose [Cur] (i : Kit.Lens) (k : TxKnob) :=
  (i.txLeg k).before stationI

/-- Trial leg icon (with the station pose). -/
def sign [Cur] (i : Kit.Lens) (k : TxKnob) :=
  icon (i.txLeg k) (pose i k)

/-- Velocity column during trial turn. -/
def front [Cur] (i : Kit.Lens) (k : TxKnob) (θ : ℝ) : X 4 :=
  ((i.txLeg k).frame θ).tp 0

/-- Trial setting realizes the nominal leg within shutter errors. -/
def Tuned (i : ℋ Kit.Lens) (k : ℋ TxKnob) :=
  ∃ d : ℋ ℝ, K.g.Dom d shutter ∧
    Leg.Stable ((txWire k i.track).leg i.index) ((wire i.track).leg i.index) d

/-- Certificate for a normalized tail launch `w` and a trial knob `k`.

* Key and travel: launch reaches the incident event with momentum
  corresponding to pole of leg frame (with normalization).
* If tuned, `w` approximates the nominal label within shutter errors
  and the turning velocity matches the nominal fan similarly. -/
structure Photo (i : ℋ Kit.Lens) (k : ℋ TxKnob) (w : ℋ (Ray.Phase 3)) (ρ : ℋ ℝ) : Prop where
  size : ordinary.Dom (sign i k) 1
  fits : Ev ((i.txLeg k).Fits stationI)
  turn : ordinary.Dom (1 : ℋ ℝ) ‖(i.txLeg k).turn‖
  enter : ordinary.Dom (1 : ℋ ℝ) ‖(pose i k).2‖
  scale : Ev (0 < ρ) ∧ ordinary.Dom ρ 1 ∧ ordinary.Dom (1 : ℋ ℝ) ρ
  key : Ev (w.2 0 = -1 ∧ X.tail w.1 = i.txLabel k)
  near : Fleck w (rail i).key
  travel :
    Ev ((rail i).nominal.state 0 w =
      (Ray.event 0 (pose i k),
       -ρ • (stationI ((i.txLeg k).event stationI)).mv (i.txLeg k).pole))
  metric :
    Ev ((rail i).nominal.g (Ray.event 0 (pose i k)) =
      stationI ((i.txLeg k).event stationI))
  sharp (h : Tuned i k) :
    K.g.Dom (w - (rail i).key) shutter
  fan (h : Tuned i k) (θ : ℋ ℝ) (ht : Ev (θ ∈ Icc 0 1)) :
    Ev (0 < front i k θ 0) ∧ ordinary.Dom (1 : ℋ ℝ) (front i k θ 0) ∧
    ordinary.Dom (fanVel i θ) 1 ∧
    K.g.Dom (front i k θ - front i k θ 0 • fanVel i θ) shutter

end Plate
open Plate

/-- Can take such a photograph; icon and transverse label stable. -/
class Photos : Prop where
  capture {i : ℋ Kit.Lens} {k : ℋ TxKnob} :
    Ev i.Ok → Ev (‖k‖ ≤ 1) → ∃ w ρ, Photo i k w ρ
  stable {i : ℋ Kit.Lens} {k m : ℋ TxKnob} :
    Ev i.Ok → Ev (‖k‖ ≤ 1) → Ev (‖m‖ ≤ 1) →
    ordinary.Dom (sign i k - sign i m) ‖k - m‖ ∧
    ordinary.Dom (i.txLabel k - i.txLabel m) ‖k - m‖

end
end

end OAI.MathematicalPhysics.VacuumCollapse.StableAttractors.Ep
