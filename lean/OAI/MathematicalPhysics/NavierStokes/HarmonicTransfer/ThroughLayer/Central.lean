module

public import OAI.MathematicalPhysics.NavierStokes.HarmonicTransfer.ThroughLayer.ShortMid

/-!
# Cylinder certificates

Paper II A16. Interior under a through-field trial.

* `Central`, `CentralOK`: central story on the Lab rail, ready for end
  patching.
* `Spans`: snapshots to verify that story. The cylinder-stage
  record can promise propagation of compatibility (old snapshot
  live ⇒ fresh snapshots live) *before* we recover compatibility
  from the rail history.
-/

open OAI.Analysis.AsymptoticField.AnalyticDisc OAI.Analysis.AsymptoticField.SeparatedParameters
open scoped OAI.Analysis.AsymptoticField.StandardScale OAI.Analysis.NormEstimates

namespace OAI.MathematicalPhysics.NavierStokes

@[expose] public noncomputable section

namespace HarmonicTransfer.ThroughLayer

open Analysis.AsymptoticField
open scoped FastPack FastEnds
variable [Scale]

/-! ## Markings -/

namespace Segment
open FiberEquations ChamberSolution
variable [EmissionCurve] [Skyline]
variable (s : Segment)

/-- Standalone properties, without vacuum or local laws. -/
structure Markings (t : s.Tale) : Prop where
  poised : Storywise (fun f => star f = f) (fun f => ∀ b i, Scroll.Poised (f b i)) t
  size : ‖t‖ ≤ scalePowerNorm 100
  narrow : ‖t.film.h‖ ≤ Real.exp (-0.20)
  rim (i) : s.OnBase s.skin.dom (fun _ => s.skin.cap) (t.rim i).h (fun _ => Real.exp (-0.20))
  quiet (b i) {x} : x ∈ s.flimsy.qSlab.dom → x.2 ∈ qBand.rims → t.film.w b i x = 0
  marker (b i) {x} : x ∈ s.flimsy.qSlab.dom →
    Skyline.night b i x.2 = 1 → Skyline.gamma b i x.2 = 0 → t.film.w b i x = 0

namespace Markings

variable {s} {t : s.Tale}

theorem real (h : s.Markings t) : s.RealStory t :=
  h.poised.imp id (fun a b i => (a b i).real)

theorem narrow_rim (h : s.Markings t) (i : Side) :
    ‖(t.rim i).h‖ ≤ Real.exp (-0.20) :=
  TrigonometricField.norm_le fun x hx => (h.rim i x hx).norm

theorem low (h : s.Markings t) : s.Low t :=
  have e : Real.exp (-0.20) < Column.reach := Real.exp_lt_exp.mpr (by norm_num)
  ⟨h.narrow.trans_lt e, fun i => (h.narrow_rim i).trans_lt e⟩

end Markings
end Segment

/-!
## Before patching

The central-cylinder solution of Paper II, A16, in the region where
it is a solution of the physical equations on the Lab rail. Gauge
data `correction` and through trial give the local vacuum on top of
the held air.
-/

section
open Gauge Schwarz FiberEquations
variable [Capacity]

abbrev Call.seed [Tune] [Seed] (c : Call) := ThroughLayer.seed (Tune.note c)

class Central where
  center : (s : Segment) → Call → s.Tale

export Central (center)

variable [Central] [EmissionCurve] [Params]

variable [Register] [ExRad] [Maker] [Inflator] [Tune] [Seed]

def centralAir (c : Call) : Atmosphere :=
  fun s i => c.seed.oldAir s i + c.common.air s + (correction c).self i s

variable [Layout] [Skyline] [ChargingGeometry.Selected] [SkylineLaw]

abbrev Call.cord (c : Call) := ThroughLayer.cord c.request.stress

structure CoreRun (c : Call) (s : Segment) : Prop where
  mark : s.Markings (center s c)
  positive (b i) {x} : x ∈ s.flimsy.qSlab.dom → 0 < cre ((center s c).thread.k b i x)
  dry : s.Dry (s.zone Valley) (center s c)
  plays : s.Plays (s.zone Core) c.cord (center s c)
  touch (i) : s.Touch (s.zone Core) (center s c) (centralAir c s) i
  seam : s.Seq (s.zone Core ∩ s.overlap) (center s c) (c.seed.old s)
  rate : s.ValleyRates (center s c)

variable [ContinuationToEmission.Prelude] [Vacuum]
  [FocusingFixedPoint.Solver] [ContinuationToEmission.EmissionFeedback]

class CentralOK : Prop where
  run {c : Call} : c.OK → ∀ s, CoreRun c s
  rig (s) : RigOn (center s) callSet
  view : ∀ c (s : Segment) b i, ∀ x ∈ s.flimsy.qSlab.dom,
    Core (Short.axial x) →
    Short.Reads (center s c) (ContinuationToEmission.EmissionFeedback.state s c) b i x

end

/-!
## Snapshots

A snapshot is the cylinder state, base and vacuum traces on one
segment. We have a snapshot for the old solution (just the seam), and
one on each segment for the bridge solution.

* To recover the actual old solution on the overlap with Keep,
  it suffices to fill in `Arrive` (some entries from the seed;
  traces on the ring; etc.).
* To depart with new data on one of the segments, we have
  analogous conditions in `Place`.

Thus we can take care of the coordinate/scale change separately
from the seam transmission of packets.
-/

section
open Gauge ContinuationToEmission Segment

/-- Cylinder region where we may compare with solutions on the rail. -/
def drum : Set (𝓡 × 𝓡) := {x | ‖x.2‖ ≤ scalePowerNorm 0.105}

abbrev inning : Set 𝓡 := {t | Keep t}

def opening := drum ∩ Prod.fst ⁻¹' inning

structure Snap (s : Segment) where
  c : State s.tile
  a : Base s.tile
  q : Side → TracePair s.tile

namespace Snap

variable {s : Segment}

/-- Synchrony of the fields that determine the cylinder story. -/
structure Matches {s' : Segment} (u : Set 𝓡) (f : Snap s) (g : Snap s') : Prop where
  state : State.Sync u f.c g.c
  base : Base.Sync u f.a g.a
  pot (e) : Packet.Sync u (f.q e).pot (g.q e).pot

def RigSlice (f : 𝓡 → Snap s) :=
  Disc (fun z => (f z).c) ∧ Disc (fun z => (f z).a) ∧
  ∀ e, Disc (fun z => ((f z).q e).pot)

def Wired (f : Snap s) (wire : Cord) :=
  ∀ b i, ∀ x ∈ s.tile.physS.qSlab.dom, f.c.weight b i x = wire b i x.2

variable [EmissionCurve]

def zone (s : Segment) (u : Set 𝓡) := {x ∈ s.zone Core | x.1.1 ∈ u}

structure RimData (a : s.Sky) (p : TracePair s.tile) (x : Face) : Prop where
  φ : a.φ (x, Schwarz.ringH x.1.2) = Packet.eval (Neck.up x).1 x.2 p.pot
  r : a.v.r (x, Schwarz.ringH x.1.2) = Packet.eval (Neck.up x).1 x.2 p.flux

variable [Vacuum]

abbrev live (f : Snap s) (region) := Holds s f.c f.a region

abbrev cyl (f : Snap s) := Gauge.story s f.c f.a f.q

/-- Common to arrival and departure. -/
structure SetUp (f : Snap s) (wire : Cord) (u : Set 𝓡) (air : s.Atmosphere) : Prop where
  valid : f.c.Valid f.a
  layer : f.c.LayerOK
  wired : f.Wired wire
  moments : f.c.Moments
  Y : f.c.Y = ContinuationToEmission.area (f.c.wall.y f.a .outer) f.c.m
  complete : Complete u f.c.wall f.a f.q
  clear : s.Clear (zone s u) air
  ring (e) : ∀ x ∈ zone s u, RimData (air e) (f.q e) x

/-- A few identities suffice on the seam. -/
structure Few (f : Snap pre) (p : pre.Tale) (b : Block) (i : Strip) (x : Lane) : Prop where
  m : (f.c.motion b i).m (Short.up x) =
    (EmissionCurve.g (Short.axial x) : 𝓒)⁻¹ * p.film.m b i x
  u : (f.c.motion b i).u (Short.up x) =
    EmissionCurve.g (Short.axial x) * p.film.u b i x + U
  l : (2 * f.c.Y b i * (f.c.motion b i).v) (Short.up x) =
    (EmissionCurve.r (Short.axial x) + p.film.h b i x) ^ 2 * p.film.v b i x
  wx : (f.c.thread b i).wx (Short.up x) =
    EmissionCurve.g (Short.axial x) * p.thread.wx b i x
  wa : (f.c.thread b i).wa (Short.up x) = p.thread.wa b i x

variable [Layout]

structure Arrive (f : Snap pre) (wire : Cord) (p : SeedPair) : Prop extends
    SetUp f wire inning p.air where
  good : p.Good wire
  positive (b i) : ∀ x ∈ pre.flimsy.qSlab.dom, Short.time x ∈ inning →
    0 < cre (p.story.thread.k b i x)
  w (b i) : (f.c.motion b i).w = 0
  wq (b i) : (f.c.thread b i).wq = 0
  pressure : f.c.wall.iPress = f.c.wall.pressure f.a .inner
  unit (b i) : (f.c.stressRes b i).k = 0
  y : ∀ x ∈ zone pre inning, Packet.eval (Neck.up x).1 x.2 (f.c.wall.y f.a .outer) =
    (EmissionCurve.r x.1.2 + p.story.outer.h x) ^ 2 / 2
  few (b i) : ∀ x ∈ pre.flimsy.qSlab.dom, x.1.1 ∈ zone pre inning →
    Few f p.story b i x

/-- In addition we will show that fresh snapshots are live on
`drum` if the old one is live on `opening`. -/
structure Place (f : Snap s) (wire : Cord) (air : s.Atmosphere) : Prop extends
    SetUp f wire Set.univ air where
  ask : Ask s f.c.wall f.a
  real (e) : star (f.q e).pot = (f.q e).pot
  small (e) : ‖(f.q e).pot‖ ≤ cost 10
  rate : f.c.LayerRate
  quiet (b i) : Quiet Set.univ (f.c.motion b i).w

end Snap
end

/-! ## Propagation between snapshots -/

open Gauge ContinuationToEmission Schwarz
variable [Capacity] [ExRad] [Maker] [Register]
variable [Prelude] [Vacuum] [FocusingFixedPoint.Solver] [Tune] [EmissionFeedback]

def fresh (c : Call) (s : Segment) : Snap s where
  c := EmissionFeedback.state s c
  a := EmissionFeedback.base s c
  q := (docket c).trace s

variable [Params] [EmissionCurve] [Seed] [Inflator]
variable [Layout] [Skyline] [ChargingGeometry.Selected] [SkylineLaw]

structure Span (c : Call) (f : Snap .pre) : Prop where
  arrive : f.Arrive c.cord c.seed
  place (s) : (fresh c s).Place c.cord (centralAir c s)
  live : f.live opening → ∀ s, (fresh c s).live drum
  seam (s) : Snap.Matches FocusingFixedPoint.seam f (fresh c s)

class Spans : Prop where
  span {c : Call} : c.OK → ∃ f, Span c f
  rig {g : 𝓡 → Call} : Disc g → (∀ z, ‖z‖ < 1 → (g z).OK) →
    ∀ s, Snap.RigSlice (fun z => fresh (g z) s)

end HarmonicTransfer.ThroughLayer

end

end OAI.MathematicalPhysics.NavierStokes
