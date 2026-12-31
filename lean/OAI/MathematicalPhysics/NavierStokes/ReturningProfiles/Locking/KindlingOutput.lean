module

public import OAI.MathematicalPhysics.NavierStokes.StableCascade.Afterburn
public import OAI.MathematicalPhysics.NavierStokes.StableCascade.PhysicalCascade.Feeds
public import OAI.MathematicalPhysics.NavierStokes.ReturningProfiles.Locking.SecantChallenge

/-!
# Slot secants through the chambers

§11: Minus and Main.

* In Minus, through the two takes on their closed intervals.
  Higher derivatives **reset on departure**, even on the
  lowest-order challenge.
* In Main, always through the higher orders. Also paying
  the hand-off (including the literal Slip).
* In both, a bonus half derivative at the pre-edit endpoint.

Main is billed in *late* units (matching hypothesized wall feedback).

See Kindling for Minus and Main through writing; Glow for activation.
-/

open OAI.Analysis.AsymptoticField OAI.MathematicalPhysics.NavierStokes.StableCascade
open scoped Hyperfinite OAI.Analysis.NormEstimates OAI.Analysis.VectorCalculus

@[expose] public noncomputable section
namespace OAI.MathematicalPhysics.NavierStokes.ReturningProfiles.Locking

open HarmonicTransfer.Asymptotic StableCascade.PhysicalCascade StableCascade.CapsuleExposure
  StableCascade.Mesh StableCascade.Calendar StableCascade.Activation Set
open scoped Analysis.VectorCalculus.FastVector

variable [SeparatedParameters.Params] [Scale] [Width] [Calendar] [Almanac] [Markers]
  [SlotSession] [Swept] [Intake] [Command] {i : ℕ}

section
variable [Departure] [MinusFeed]

structure Sparked (c : Challenge i) : Prop where
  side : c.P.Cargo .late .send (m+2) (m+1) (high 929.45 i) (high 944.9 i)
    (fun b => Departure.side (c.s b))
  direct : c.P.Cargo .early .send (m+2) (m+1) (high 929.45 i) (high 944.9 i)
    (fun b => Departure.direct (c.s b))
  proxy : c.P.Bill (high 944.9 i) (fun b => Departure.proxy (c.s b))
  minus : c.full = true → ∀ k : Take, ∀ t ∈ k.minus,
    c.P.Jets (m+2) (m+1) m (high 929.99 i) (high 944.9 i)
      (fun b => MinusFeed.minusQ (c.s b) k t) univ
  marker : c.full = true → ∀ d ∈ Markers.donors i,
    c.P.Holders (m+2) (m+1) (high 929.99 i) (high 944.9 i)
      (fun b => MinusFeed.minusQ (c.s b) .pre 0.027) d.band

class SparkReady : Prop where
  good : Ev i, ∀ c : Challenge i, Sparked c

end

section
variable [Overture] [Screens] [Lilt.Pilot] [ClimateLine] [Midpoint] [Valve]
  [AmbientField.Climate] [Main.Downbeat] [PressureFeedback.Cage.Cloud]

structure Written (c : Challenge i) : Prop where
  proxy : c.P'.Bill (high 930.5 i) (fun b => Burner.proxy (c.s b))
  q : ∀ t ∈ Lilt.times,
    c.P'.Jets (m+2) (m+1) m (high 930 i) (high 930.5 i)
      (fun b => (Burner.span (c.s b)).q i t) univ
  marker :
    c.P'.Holders (m+2) (m+1) (high 930 i) (high 930.5 i)
      (fun b => (Burner.span (c.s b)).q i 0.18) (Metric.closedBall 0 (CavityDisplay.cabin i))
  wake : c.P'.Bill (high 930.5 i) (fun b => Burner.wake (c.s b))
  slip {g : Locking.Grade} : g ≠ .base → R.Slip i (g.read c.P' (fun b => Afterburn.slip (c.s b)))
  start :
    c.P'.Jets (m+2) (m+1) m (high 930 i) (high 930.5 i)
      (fun b => Afterburn.fire (c.s b) 0.18) univ

class WriteReady : Prop where
  good : Ev i, ∀ c : Challenge i, Written c

end

variable [Lighthouse] [Afterburn]

structure Agleam (c : Challenge i) : Prop where
  proxy : c.P'.Bill (high 931 i) (fun b => Lighthouse.proxy (c.s b))
  q : ∀ t ∈ R.life i,
    c.P'.Jets (m+2) (m+1) m (high 931 i) (high 931 i)
      (fun b => (Afterburn.span (c.s b)).q i t) univ

class Radiance : Prop where
  good : Ev i, ∀ c : Challenge i, Agleam c

end OAI.MathematicalPhysics.NavierStokes.ReturningProfiles.Locking
