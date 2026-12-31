module

public import OAI.MathematicalPhysics.NavierStokes.StableCascade.Activation.Charter
public import OAI.MathematicalPhysics.NavierStokes.StableCascade.Burner
public import OAI.MathematicalPhysics.NavierStokes.StableCascade.AmbientField.Climate

/-!
# Through activation (Main, physical)

For sessions of the meshed slot. Paper IV §§GM, GV.
Continues the burner literally with just the charge jump; we pay
also for the tails on both sides here. Completed before asking
for the wall solver or proving through-display receipts.
-/

open OAI.Analysis.AsymptoticField OAI.Analysis.Fourier.RectangularTorus

open OAI.Analysis.AsymptoticField.SeparatedParameters OAI.Analysis.Calculus.JetBounds
open OAI.Analysis.VectorCalculus
open scoped OAI.Analysis.AsymptoticField.Hyperfinite OAI.Analysis.NormEstimates

namespace OAI.MathematicalPhysics.NavierStokes

@[expose] public noncomputable section

namespace StableCascade

open HarmonicTransfer.Asymptotic Set Mesh PhysicalCascade PressureFeedback ChamberPackets Cage Main
open Activation
open scoped FastVector

variable [SlotSession]

/-- The body segment to use from charge time. See `AfterburnStep`
for deployment and `Screening.Assembly` for use. -/
class Afterburn where
  span : ∀ {i}, Session i → CavityDisplay.Span

namespace Afterburn
open ClimateLine (env)

section

variable [Scale] [Params] [Width] [Screens] [Lilt.Pilot]
  [ClimateLine] [Midpoint] [Lighthouse]

/-- Total proxy minus its writing part, hence the signal
attributable to this segment. -/
def proxy {i} (s : Session i) := Lighthouse.proxy s - Burner.proxy s

lemma tape {i} (s : Session i) : Lighthouse.proxy s = Burner.proxy s + proxy s :=
  (add_sub_cancel ..).symm

variable [Calendar] [Command] [Afterburn] [Valve] [AmbientField.Climate]
  [Almanac] [Downbeat] [ReelClock] [Castle]

/-- Redeemed for the whole body segment: equation, climate,
charge (on the cut region), tail protection through this and
prior segment on the outer seal, nominal comparisons either side
of handoff. In particular the charge agreement needn't specify
an exact jump on all of space. -/
structure Ticket {i} (s : Session i) : Prop where
  fee : (span s).Fee i 0.18 (lastTime i) (high 947.6 i) (CavityDisplay.postRad i) (proxy s)
  climate : EqOn (span s).H (AmbientField.Climate.fire s) (R.window i)
  speed : (span s).σ = R.speed (env s)
  visc (t) : (span s).ν t = vpow (-2) i * ((span s).σ t * (env s).2.1)
  dawn : Blank s → ∀ t ∈ R.life i, bcNorm (m + 10) ((span s).H t) ≤ high 947.6 i
  charge (x) : ‖x‖ ≤ CavityDisplay.cut i →
    (span s).w 0.18 x - Burner.whirl s 0.18 x = Valve.charge s x
  prior_tail : ∀ t ∈ Lilt.times, ∀ x ∈ R.region i, D i t x ≤ 0.32 →
    ‖Burner.whirl s t x‖ ≤ chilly 0.011 i
  tail : ∀ t ∈ R.life i, ∀ x ∈ R.region i, D i t x ≤ 0.32 →
    ‖(span s).w t x‖ ≤ chilly 0.011 i
  early : ∀ t ∈ Icc 0.18 (ReelClock.a i), ∀ x, ‖(span s).w t x‖ ≤ (big 302 i)⁻¹
  late : ∀ t ∈ Icc (ReelClock.a i) (lastTime i), ∀ x, ‖x‖ ≤ CavityDisplay.cut i →
    ‖(span s).w t x - Castle.ω i t x‖ ≤ (big 303 i)⁻¹

/-- Also respect the required past — even for a knot at charge
time after the update. -/
structure Given (i : ℕ) : Prop where
  times : 0.18 ≤ ReelClock.a i
  ticket (s : Session i) : Ticket s
  past {s s' : Session i} {a j} : Past s s' a j → Mature i a j →
    EqOn (span s).w (span s').w (Icc 0.18 (Calendar.time i a j))

class Glowing : Prop where
  good : Ev i, Given i

end

/-! ### Literal clearance -/

variable [Scale] [p : Params] {i : ℕ}

variable [Valve] [AmbientField.Climate]

def jump (s : SlotSession.Session i) := periodize (AmbientField.P i) (Valve.charge s)

def mist (s : SlotSession.Session i) : R.Movie :=
  fun t => AmbientField.Climate.e s t

variable [Width] [Screens] [Lilt.Pilot] [ClimateLine] [Midpoint]

def inlet (s : SlotSession.Session i) : R.Inp i := (Burner.wake s, env s)

/-- The literal slip: reconcile both the prior whirl and the jump. -/
def slip (s : SlotSession.Session i) : Flow :=
  Burner.whirl s 0.18 + jump s - curl (Burner.wake s)

variable [Downbeat] [Cloud]

def weather (s : SlotSession.Session i) := R.plus (R.load (env s)) (mist s)

def fire (s : SlotSession.Session i) := R.run (inlet s) (slip s) (mist s)

theorem handoff (s : SlotSession.Session i) : fire s 0.18 = Burner.whirl s 0.18 + jump s := by
  rw [fire, R.initial]
  exact add_sub_cancel _ _

variable [Almanac] [Tests.Cuts] [Castle]

/-- Prices not delivered by the chamber machine: to be checked
at the hand-off. -/
structure Restarted (s : SlotSession.Session i) : Prop where
  slip_ok : R.Slip i (slip s)
  mist_ok : R.Mist i (high 954.5 i • mist s)
  prior : ∀ t ∈ Lilt.times, R.Tail i t 0.42 0.017 (Burner.whirl s t)
  cost : bcNorm m (fire s 0.18) ≤ high 947.6 i
  spot : EqOn (jump s) (Valve.charge s) (R.region i)

/-- Prices for the deployed path. -/
structure Path (s : SlotSession.Session i) : Prop extends Restarted s where
  sustained : R.Sustained i (weather s) (fire s)
  dawn : R.Dawn i (R.load (env s))
  clearance : R.Clearance (inlet s)

/-- Installed in literal form (for Paper V). -/
class Ignition [Afterburn] : Prop where
  good : Ev i, ∀ s : SlotSession.Session i, Path s
  whirl {i : ℕ} (s : SlotSession.Session i) : (Afterburn.span s).w = fire s
  ambient {i : ℕ} (s : SlotSession.Session i) : (Afterburn.span s).H = (weather s).H

end Afterburn
end StableCascade

end

end OAI.MathematicalPhysics.NavierStokes
