module

public import OAI.MathematicalPhysics.NavierStokes.HarmonicTransfer.LayerCharging.Stage
public import OAI.MathematicalPhysics.NavierStokes.HarmonicTransfer.LayerCharging.LayerChargingDial
import OAI.MathematicalPhysics.NavierStokes.HarmonicTransfer.LayerCharging.Sample


open OAI.Analysis.AsymptoticField.AnalyticDisc OAI.Analysis.AsymptoticField.SeparatedParameters
open scoped OAI.Analysis.NormEstimates

namespace OAI.MathematicalPhysics.NavierStokes

@[expose] public noncomputable section
namespace HarmonicTransfer.LayerCharging

open Analysis.AsymptoticField
open scoped FastPack

variable [Scale] [Params] [FarApart] [MovingLoop]

/-- Transverse derivative on the angular lift. Uses that the phase in
physical angle is `period * ξ + h` with h periodic in ξ, for matching.
Restricted to that phase it gives the derivative in q. -/
def Dial.pass (d : Dial) (h : Plain) (f : Echo) : Echo :=
  d.turn f + call (dqP h) * d.rot f

variable [Choir]

/-- Split lifted through primitive: `p.1` is its mean-free part; `p.2` is
the remaining plain source to integrate. On front blocks the latter
is simply the angular mean. On reserves (possibly weak phase shear) we
allow it to differ. -/
structure Refrain (slow : Bool) (b : Block) (s : Strip) (h : Plain) (f : Echo)
    (p : Echo × Plain) : Prop where
  clear : ClearEcho slow (dial b s) p.1
  plain : Clear slow (dial b s).qRate p.2
  mean : (dial b s).avg p.1 = 0
  bound {x A} : x ∈ LayerCharging.plain.dom →
    (∀ q ∈ qBand.dom, (dial b s).At f (x.1, q) A) →
    (dial b s).At p.1 x A ∧ ‖p.2 x‖ ≤ A
  front : b < .reserve → p.2 = (dial b s).avg f
  mute : (dial b s).osc f = 0 → p = (0, (dial b s).avg f)
  bound_osc {x A} : x ∈ LayerCharging.plain.dom →
    (∀ q ∈ qBand.dom, (dial b s).At ((dial b s).osc f) (x.1, q) A) →
    (dial b s).At p.1 x A
  pass {x} : x ∈ LayerCharging.plain.dom →
    let d := dial b s
    let α := d.alpha x.2 (d.phase h x)
    Packet.ev (x, α) (d.pass h p.1) = Packet.ev (x, α) (f - call p.2)

variable [Riff]

class RiffLaw : Prop where
  tuned_clear {b s h} : Tuned b s h → Clear false (dial b s).qRate h
  tuned_norm {b s h} : Tuned b s h → ‖h‖ ≤ scalePowerNorm 3
  refrain {b s h f slow} : Tuned b s h → ClearEcho slow (dial b s) f →
    (slow = true → (dial b s).osc f = 0) →
    Refrain slow b s h f (riff b s h f)
  riff_disc {b s} {h : 𝓡 → Plain} {f : 𝓡 → Echo} : Disc h → Disc f →
    (∀ z, ‖z‖ < 1 → Tuned b s (h z)) →
    (∀ z, ‖z‖ < 1 → ClearEcho false (dial b s) (f z)) →
    Disc (fun z => riff b s (h z) (f z))

export RiffLaw (tuned_clear tuned_norm refrain riff_disc)

variable [RiffLaw]
variable {slow : Bool} {b : Block} {s : Strip} {h : Plain} {f : Echo} {p : Echo × Plain}

theorem Refrain.deriv (hp : Refrain slow b s h f p) (ht : Tuned b s h) :
    dqS ((dial b s).sample h p.1) = (dial b s).sample h f - audible p.2 := by
  have hn := tuned_norm ht
  rw [Dial.dqS_sample _ hn (tuned_clear ht).real,
    ← Dial.sample_call (dial b s) hn, ← map_sub]
  apply Packet.ext_ev
  intro x hx
  rw [Dial.sample_apply _ hn _ hx, Dial.sample_apply _ hn _ hx]
  exact hp.pass hx

end HarmonicTransfer.LayerCharging

end

end OAI.MathematicalPhysics.NavierStokes
