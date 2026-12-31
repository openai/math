module

public import OAI.MathematicalPhysics.NavierStokes.StableCascade.DeletionAnchor
public import OAI.MathematicalPhysics.NavierStokes.StableCascade.CascadeTransport.Gimbal
public import OAI.MathematicalPhysics.NavierStokes.StableCascade.SensingAperture.Altimeter
public import OAI.MathematicalPhysics.NavierStokes.StableCascade.Splice
public import OAI.MathematicalPhysics.NavierStokes.StableCascade.SensingAperture.Layout
public import OAI.MathematicalPhysics.NavierStokes.StableCascade.Round

/-!
# Deletion and the challenge

IV §CA.3. Public interface.

* Input witnesses: `Exhibitor` (velocity over the aperture for the positive
  reference plays).
* Output for any of these witnesses on a solved probe: `Colour`.
  For the positive reference plays this exhibits the reference matrix and
  its probe as exactly the direct-column read (and variation thereof)
  of anchor data. Before choosing the signs.
* Output after taking the signs and finding the visible play: `Engraved`,
  the direct term of the comparison. Through the spliced reading; for every
  probe.
-/

open OAI.Analysis.AsymptoticField.Hyperfinite OAI.Analysis.AsymptoticField.SeparatedParameters
open scoped OAI.Analysis.NormEstimates OAI.Analysis.VectorCalculus

namespace OAI.MathematicalPhysics.NavierStokes

@[expose] public noncomputable section

namespace StableCascade.Deletion
open Analysis.AsymptoticField RegularStages SensingAperture ClampProbe
open scoped FastCol DelayedFeedback.FastGL

section
open HarmonicTransfer TwoRegionControl

variable [Scale]

/-- Aperture booking chart in CW coordinates, fixed throughout probing. -/
class Docking where
  chart : Field

variable [Params] [Width] [Activation.Screens]

open CascadeTransport in
/-- Aperture pose identity; time warping variation `c`. -/
structure SightingLevel {g : Leg} (x : Dot (CascadeTransport.Air g).X)
    (t : Hyper ℝ) (c : 𝓡) : Prop where
  rate0 : (vapor ((steam g).run x.l).val t).1 = 0
  rate : (vapor ((steam g).run x.l).vel t).1 = c
  pose : (vapor ((steam g).run x.l).val t).2.1 = CascadeTransport.ident
  level : CascadeTransport.level x t

/-- Instantaneous velocities displaying all the way through each leg's
part of the aperture. -/
structure Sight (f : Film) (u : Altimeter) : Prop where
  ok : u.Ok
  sail {t} : t ∈ Leg.sail.active → t.col ∈ times →
    SightingLevel f.air1 t (f.slotting.vel.2.1 t) ∧ ∀ x ∈ room,
      CascadeTransport.localWind f.air1 t (ofSide x) =
        rSide • (u.velocity x t, u.variation x t)
  issue {t} : t ∈ Leg.issue.active → t.col ∈ times →
    SightingLevel f.air2 t (f.slotting.vel.2.1 t) ∧ ∀ x ∈ room,
      CascadeTransport.localWind f.air2 t (ofSide x) =
        rSide • (u.velocity x t, u.variation x t)

variable [FarApart] [Docking]

/-- A velocity witness over the aperture (base and variation),
with tickets enabling passenger increment arguments relative to booking. -/
structure Display (f : Film) (l : Lease) : Prop where
  offsets {t} : t ∈ times → ∀ z ∈ a.domain, out (l.X t z) ∈ room
  clock {t : Hyper ℝ} : t ∈ Hyper.colRange times → l.clock t.col = f.slotting.vel.2.1 t
  ticket : ∃ u, Sight f u ∧ u.Booked Docking.chart l.clock l

end

wvariable Palette Running Docking PacketTravel.Reservation

/-- Positive-reference plays have through-aperture velocity witnesses. -/
class Exhibitor : Prop where
  aligned : PacketTravel.Reservation.tickets.Aperture Docking.chart
  showings (a : Shot space) : ∃ l, Display (plusRef.frame a) l

wvariable Reference MemoryGeometry.Roster

/-- Deterministic-facing data, before choosing challenge signs. -/
class Colour : Prop where
  anchors (a : Shot space) {l} : Display (plusRef.frame a) l →
    ∃ r, Anchor cues l r reference.K (reference.dotK (refZip a))

wvariable Visible SignChoice CascadeTransport.Express CascadeTransport.Fleet CapsuleExposure.Gates

/-- Signal from signed aperture emitters entering the visible microphone. -/
def flashback (a : Shot space) : Dot ca.Y :=
  (ca.matSign reference.K chosenSign + reference.mean,
    ca.matSign (reference.dotK (refZip a)) chosenSign + reference.dotMean (refZip a))

/-- Comparison of visible microphone reading against the
deleted reading plus direct signal. Dual (both nominal and variation). -/
class Engraved : Prop where
  error (a : Shot space) :
    let f := visible.frame a
    let g := visible.frame a.next
    ‖balance g.dr g.micRead - (balance g.dr (splice f g) + ca.gain • flashback a)‖ ≤
      Real.exp (-ca.t - 80 * ca.p)

end StableCascade.Deletion

end

end OAI.MathematicalPhysics.NavierStokes
