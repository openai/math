module

public import OAI.MathematicalPhysics.NavierStokes.HarmonicTransfer.FiberEquations.Definition
public import OAI.MathematicalPhysics.NavierStokes.HarmonicTransfer.State
public import OAI.MathematicalPhysics.NavierStokes.HarmonicTransfer.Common
import OAI.MathematicalPhysics.NavierStokes.HarmonicTransfer.Envelopes


open scoped OAI.Analysis.NormEstimates

namespace OAI.MathematicalPhysics.NavierStokes

@[expose] public noncomputable section
namespace HarmonicTransfer

open Analysis.AsymptoticField ExteriorPotential ThroughLayer
open scoped FastPack

variable [Scale]

namespace Gauge
open FiberEquations

/-- Raw potential and (r∂ᵣ) at the unit cylinder. -/
abbrev TracePair (τ : Tile 𝓡) := Sheet τ × Sheet τ

variable {τ : Tile 𝓡}

namespace TracePair

variable (q : TracePair τ)

abbrev pot := q.1
abbrev flux := q.2

/-- Raw potential over the graph of area y. -/
def phi (y : Sheet τ) : Sheet τ :=
  q.pot + incInt y (Packet.red q.pot) q.flux .w

def vel (y : Sheet τ) : Dir → Sheet τ :=
  incVel y (Packet.red q.pot) q.flux

/-- Potential and velocity traces from harmonic continuation,
in physical cylindrical components. Arguments: area and radius of
the graph. -/
def atY (y r : Sheet τ) : Air (Sheet τ) :=
  (q.phi y, r * q.vel y .w, q.vel y .z, r * q.vel y .a)

end TracePair

/-- Convenient cylinder norm/structure for controlling low-mode bulk
fields and high-mode support. -/
structure Sig (s : Segment) (f : Sheet s.tile) (A : ℝ) : Prop where
  bound : ‖f‖ ≤ A
  real : star f = f
  time {i} : Label.low i → TrigonometricField.Rate (1, 0) (fun x => s.tFreq x.1) (f i)
  space {i} : Label.low i → TrigonometricField.Rate (0, 1) (fun x => s.zFreq x.1 x.2) (f i)
  high {i} : ¬Label.low i → ∀ x ∈ s.slab.dom, scalePowerNorm 0.09 ≤ ‖x.2‖ → f i x = 0

end Gauge

/-- Raw pair (actual potential and radial velocity) from common incident fields. -/
abbrev ThroughLayer.Common.pair [Capacity] (c : Common) (s : Segment) : Gauge.TracePair s.tile :=
  (c.pot s, Packet.red (c.flux s))

/-!
## Inputs to the cylinder vacuum construction

We ask certain qualitative rates on low labels, and
outer support and (for the input to the gauge only) high-label
spatial carrier information. `Ask` asks only for estimates; `Anchors`
includes the identities which pin down the scalar gauge on the incoming
seam.
-/

namespace ContinuationToEmission.Wall

variable [Vacuum] {τ : Tile 𝓡} (w : Wall τ) (a : Base τ)

def bern (e : Side) :=
  fullBern e (w.y a e) (w.f a e) (a.p e) (a.W e)

/-- Flat Neumann primitive (self). -/
def flat (e : Side) :=
  cvt e (w.y a e) (w.f a e)

/-- Total potential increment on going from flat to graph. -/
def rise (e : Side) :=
  intVel e (w.y a e) (w.f a e) .w + incInt (w.y a e) (a.p e) (a.W e) .w

/-- Pressure given a total flat potential (raw). -/
def raw (e : Side) (P : Sheet τ) :=
  let φ := P + w.rise a e;
  -(Packet.dt φ + U • Packet.dz φ) + w.bern a e

end ContinuationToEmission.Wall

namespace Gauge
open ContinuationToEmission

/-- Adds high spatial carrier information. -/
structure Symbol (s : Segment) (f : Sheet s.tile) (A : ℝ) : Prop extends Sig s f A where
  zHigh {i} : ¬Label.low i → TrigonometricField.ZSlow .wide i (f i)

theorem Symbol.of_low {s : Segment} {f : Sheet s.tile} {A : ℝ}
    (bound : ‖f‖ ≤ A) (real : star f = f)
    (low : ∀ i, ¬Label.low i → f i = 0)
    (time : ∀ i, TrigonometricField.Rate (1, 0) (fun x => s.tFreq x.1) (f i))
    (space : ∀ i, TrigonometricField.Rate (0, 1) (fun x => s.zFreq x.1 x.2) (f i)) :
    Symbol s f A where
  bound := bound
  real := real
  time _ := time _
  space _ := space _
  high h x _ _ := by rw [low _ h]; rfl
  zHigh h := by
    rw [low _ h]
    exact TrigonometricField.ZSlow.zero

/-- Wide symbol used by the emitting solver. -/
structure Wide (f : Skt) (A : ℝ) : Prop where
  bound : ‖f‖ ≤ A
  real : star f = f
  «macro» : Packet.Macro .wide f

variable [Vacuum]

structure Bounds {τ : Tile 𝓡} (w : Wall τ) (a : Base τ)
    (p : Sheet τ → ℝ → Prop) : Prop where
  y (e : Side) : p (w.y a e) (cost 0.002)
  bern (e : Side) : p (w.bern a e) (cost 0.002)
  pot (e : Side) : p (w.pot a e) (cost 0.002)
  rise (e : Side) : p (w.rise a e) (cost 0.002)
  flat (e : Side) : p (w.flat a e) (cost 0.002)
  out : p (flatPotOut (w.flat a .outer)) (cost 0.002)
  G : p w.G (cost 0.002)
  R : p w.R (cost 2)

abbrev Ask (s : Segment) (w : Wall s.tile) (a : Base s.tile) :=
  Bounds w a (Symbol s)

abbrev WideAsk (w : Wall timeTile) (a : Base timeTile) :=
  Bounds w a Wide

/-- Compatibility pinning the gauge on the incoming seam.
`H` is the incoming raw flat potential (including the common incident). -/
structure Anchors (s : Segment) (w : Wall s.tile) (a : Base s.tile)
    (H : Side → Sheet s.tile) : Prop where
  jump : Sig s (H .inner - H .outer) (cost 4)
  fits (e : Side) : Packet.red (H e) = a.p e
  flat (e : Side) : Packet.Sync {t | Overlap t} (w.flat a e) (0 : Sheet s.tile)
  seam : Packet.Sync {t | Overlap t}
    (w.raw a .inner (H .inner) + w.G - w.raw a .outer (H .outer)) w.R

/-- Properties of the total flat traces required to reconstruct the
solution, on a time region. We record actual raw pressure compatibility,
not just a reduced identity. -/
structure Complete {τ : Tile 𝓡} (times : Set 𝓡)
    (w : Wall τ) (a : Base τ) (q : Side → TracePair τ) : Prop where
  flux (e : Side) : Packet.Sync times (q e).flux (Packet.red (w.flat a e) + a.W e)
  pot (e : Side) : Packet.Sync times (Packet.red (q e).pot) (flatPot e (w.flat a e) + a.p e)
  pressure : Packet.Sync times
    (w.raw a .inner (q .inner).pot + w.G - w.raw a .outer (q .outer).pot) w.R

end Gauge

end HarmonicTransfer

end

end OAI.MathematicalPhysics.NavierStokes
