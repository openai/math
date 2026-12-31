module

public import OAI.MathematicalPhysics.NavierStokes.HarmonicTransfer.TracesAtFlatCylinder
public import OAI.MathematicalPhysics.NavierStokes.HarmonicTransfer.Exchange
public import OAI.MathematicalPhysics.NavierStokes.HarmonicTransfer.Cubic
public import OAI.MathematicalPhysics.NavierStokes.HarmonicTransfer.FiberEquations.Index
public import OAI.Analysis.AsymptoticField.SmoothSawtooth
public import OAI.MathematicalPhysics.NavierStokes.HarmonicTransfer.ThroughLayer.Statement
public import OAI.MathematicalPhysics.NavierStokes.HarmonicTransfer.State
public import OAI.Analysis.AsymptoticField.StandardScale.Definition


open OAI.Analysis.AsymptoticField.AnalyticDisc OAI.Analysis.AsymptoticField.StandardScale
open scoped OAI.Analysis.NormEstimates

namespace OAI.MathematicalPhysics.NavierStokes

@[expose] public noncomputable section
namespace HarmonicTransfer

open Analysis.AsymptoticField

open ExteriorPotential ThroughLayer
open scoped FastPack
variable [Scale]

section
open Schwarz

/-- Cylinder walls, bases, and incoming potential. -/
abbrev Gauge.Docket :=
  (∀ s : Segment, ContinuationToEmission.Wall s.tile) ×
    (∀ s : Segment, ContinuationToEmission.Base s.tile) × (Side → Trace)

namespace FastPack
open scoped FastAv -- NormedSpace Pi shortcut

fast_stage Gauge.Docket

end FastPack

namespace Gauge
namespace Docket

variable (d : Docket)

abbrev wall := d.1
abbrev base := d.2.1
abbrev H (s : Segment) := fun e => d.2.2 e s

structure Fit [Vacuum] : Prop where
  ask (s) : Ask s (d.wall s) (d.base s)
  anchors (s) : Anchors s (d.wall s) (d.base s) (d.H s)
  valid (s) : (d.wall s).Valid (d.base s)
  gap (s) : (d.wall s).gap (d.base s) = Packet.red (d.wall s).R
  wall : ContinuationToEmission.Wall.Sync {t | Early t} (d.wall .pre) (d.wall .full)
  base : ContinuationToEmission.Base.Sync {t | Early t} (d.base .pre) (d.base .full)
  H (e) : Packet.Sync {t | Early t} (d.H .pre e) (d.H .full e)

/-- Incoming cylinder traces. -/
def incoming (s : Segment) (e : Side) : TracePair s.tile :=
  (d.H s e, (d.base s).W e)

end Docket

variable [ExRad]

class Maker where
  make : Docket → Delta

export Maker (make)

variable [Maker]

namespace Docket

/-- Total traces. -/
def trace (d : Docket) (s : Segment) (e : Side) : TracePair s.tile :=
  d.incoming s e + ((make d).total e).trace s

end Docket

variable [Vacuum] [PhysicalExtension.Operator]

class Law : Prop where
  rig : RigOn make {d : Docket | d.Fit}
  ready {d : Docket} : d.Fit → (make d).Ready
  complete {d : Docket} : d.Fit →
    ∀ s, Complete Set.univ (d.wall s) (d.base s) (d.trace s)
  bulk {d : Docket} : d.Fit → ∀ s e,
    let g := (d.wall s).flat (d.base s) e
    let P := ((make d).total e).pot s
    Packet.red P = flatPot e g ∧
      ((make d).total e).deep s = PhysicalExtension.bulk e (g, P)

end Gauge

end

/-!
## Layer solution associated to cylinder data

Interface for verifying the cylinder equations in A16.
Once the cylinder data are completed (the gauge recovered), turn them
into a story: the actual heights, velocities and pressures.

We have both directions of verification.

* Given solved cylinder equations, obtain a physical solution (including
  the velocity and pressure matches, stated here with the traces computed
  on the cylinder). This is used to read off the central solution to be
  glued with the ends.
* For data from the incoming solution, we need to go in the other direction.
  Given an existing solution, which agrees on certain fields including
  density and outer height, we get the full solution match and verification
  of cylinder equations there. The required velocity/pressure match can
  even be conditional on having verified *both* interface heights.

These are local in $(t,z)$; we work here in boosted coordinates. For
transferring to/from the story on a closed meridian one can then use the
general change-of-coordinates rules, separately.
-/

namespace Gauge

open Set FiberEquations ContinuationToEmission
open scoped FastEnds

section

variable (s : Segment)

abbrev et : Face := ((1, U), 0)

/-- The same tile for physical fields as on the reference loop, here in
cylinder coordinates (boosted axial position). -/
abbrev page : Page Face s.Ground s.Bulk 𝓒 := FiberEquations.fld s.flimsy et Face.ex Face.ea

/-- Straight coordinates on the cylinder. Axial motion is stored
only in a large region (through axial position nep .2). -/
def surface : FiberEquations.Wall s.Ground :=
  let Z := TrigonometricField.build s.flimsy fun x =>
    csaw (ns 1) (x.1.2 - U * x.1.1)
  .mk 1 Z 1 0

def plain : Face →L[𝓡] Face × 𝓡 :=
  (ContinuousLinearMap.id 𝓡 Face).prod 0

def plainQ : Lane →L[𝓡] QSite :=
  (plain.prodMap (.id 𝓡 𝓡)).prodMap (.id 𝓡 𝓡)

theorem plain_maps : s.flimsy.Maps s.tile.physS plain :=
  .linear _ (fun _ h => ⟨h, trivial⟩) (fun _ h =>
    ⟨⟨⟨h.1.1.width, h.1.2.width⟩, h.2.width⟩, physAxis.zero_mem_cap⟩)

theorem plainQ_maps : s.flimsy.qSlab.Maps s.tile.physS.qSlab plainQ :=
  (((plain_maps s).comp_fst.prodMk .snd).comp_fst.prodMk .snd)

/-- Physical play in cylinder coordinates. -/
def play : Sheet s.tile →L[𝓒] s.Ground :=
  (TrigonometricField.pull (plain_maps s)).comp s.tile.deckS.play

theorem play_apply (p : Sheet s.tile) {x} (hx : x ∈ s.flimsy.dom) :
    play s p x = s.tile.deckS.play p (x, 0) :=
  TrigonometricField.pull_apply (plain_maps s) _ hx

def trim (f : s.tile.physS.FVol) : s.Bulk :=
  fun b i => TrigonometricField.pull (plainQ_maps s) (f b i)

theorem trim_apply (f) (b i) {x} (hx : x ∈ s.flimsy.qSlab.dom) :
    trim s f b i x = f b i (plainQ x) :=
  TrigonometricField.pull_apply (plainQ_maps s) _ hx

variable (c : State s.tile) (a : Base s.tile) (q : Side → TracePair s.tile)

abbrev weight : s.Bulk := trim s c.weight

def rad (e : Side) := Cub.sqrt (2 * c.wall.y a e)

/-- Potential and velocity traces to compare the layer with. -/
def onto (e : Side) : Air s.Ground :=
  ((q e).atY (c.wall.y a e) (rad s c a e)).via (play s)

/-- Displacement on the layer. -/
def height : s.Bulk :=
  Cub.sqrt (2 * trim s c.Y) - 1

variable [Vacuum]

def rim (e : Side) : Rim s.Ground :=
  (play s (rad s c a e - 1), play s (c.wall.raw a e (q e).pot))

/-- Raw pressure, from the inner edge. -/
def pressure : s.Bulk :=
  (page s).lift (rim s c a q .inner).p + trim s (mountF c.g)

/-- The cylinder story. Note the correction in axial velocity. -/
def story : s.Tale :=
  let t := fun j => trim s (c.field j)
  Story.mk
    (Film.mk (t .u - U • 1) (t .v) (t .w) (t .m) (height s c) (pressure s c a q))
    (Thread.mk (t .wx) (t .wa) (t .wq) (t .k))
    (rim s c a q .inner) (rim s c a q .outer)

theorem story_rim (e : Side) : (story s c a q).rim e = rim s c a q e := by
  cases e <;> rfl

variable (times : Set 𝓡) (region : Set (𝓡 × 𝓡))

/-- Face region for comparison (all angles). -/
def over := {x ∈ s.flimsy.dom | x.1 ∈ region}

/-- Shared requirements for solution verification in either direction. -/
structure Background : Prop where
  valid : c.Valid a
  layer : c.LayerOK
  moments : c.Moments
  Y : c.Y = ContinuationToEmission.area (c.wall.y a .outer) c.m
  complete : Complete times c.wall a q
  openTimes : IsOpen times
  patch : IsOpen (over s region)
  times_mem {x} : x ∈ over s region → x.1.1 ∈ times
  near {x} : x ∈ over s region → ‖x.1.2‖ ≤ scalePowerNorm 0.2

/-- Physical equations for the cylinder data. -/
structure Holds : Prop where
  layer : c.Local a region
  kin (e : Side) : Invisible region (a.kin e)

variable (S : s.Tale)

abbrev Plays := (page s).Laws (over s region) (surface s) (weight s c) S

abbrev Touch := ∀ e, (page s).Meets (over s region) (surface s)
  (S.rim e) (onto s c a q e).φ (onto s c a q e).v

/-- Physical solution. -/
structure Solved : Prop where
  laws : Plays s c region S
  meets : Touch s c a q region S

/-- Hypotheses for verification in reverse: we already have
a solution, with certain fields agreeing. -/
structure Known : Prop where
  quiet (b i) : Quiet region (c.motion b i).w
  unit (b i) : (c.stressRes b i).k = 0
  pressure : c.wall.iPress = c.wall.pressure a .inner
  laws : Plays s c region S
  touch : (∀ e, (page s).Base (over s region) (S.rim e).h (rim s c a q e).h) →
    Touch s c a q region S
  m : (page s).Layer (over s region) S.film.m (trim s c.m)
  u : (page s).Layer (over s region) S.film.u (trim s (c.field .u) - U • 1)
  angular : (page s).Layer (over s region) ((1 + S.film.h) ^ 2 * S.film.v)
    (trim s (2 * c.Y * c.field .v))
  w : (page s).Layer (over s region) S.film.w (trim s (c.field .w))
  wx : (page s).Layer (over s region) S.thread.wx (trim s (c.field .wx))
  wa : (page s).Layer (over s region) S.thread.wa (trim s (c.field .wa))
  wq : (page s).Layer (over s region) S.thread.wq (trim s (c.field .wq))
  outer : (page s).Base (over s region) ((1 + S.outer.h) ^ 2) (play s (2 * c.wall.y a .outer))
  branch {x} : x ∈ over s region → ∀ b i, ∀ y ∈ yBand.dom, ∀ q ∈ qBand.dom,
    ‖S.film.h b i ((x, y), q)‖ < 1 ∧ 0 < cre (S.thread.k b i ((x, y), q))

variable (s' : Segment) (S' : s'.Tale)

abbrev lanesSync (f : s.Bulk) (g : s'.Bulk) :=
  ∀ b i, TrigonometricField.Sync times (f b i) (g b i)

/-- Agreement of cylinder stories. -/
structure StorySync (times : Set 𝓡) (S : s.Tale) (S' : s'.Tale) : Prop where
  cell (j) : lanesSync s times s' (S.cell j) (S'.cell j)
  base (j) : TrigonometricField.Sync times (S.base j) (S'.base j)

/-- Regularity and very coarse size bounds. -/
abbrev Regular :=
  Storywise (fun f => star f = f ∧ ‖f‖ ≤ scalePowerNorm 1 ∧ TrigonometricField.Trig Face.ea f)
    (fun f => ∀ b i, star (f b i) = f b i ∧ ‖f b i‖ ≤ scalePowerNorm 1 ∧
      (f b i).Periodic (((0, 2 * cpi), 0), 0)) S

end

variable [Vacuum]

/-- Better axial directions off the support of high labels. -/
def offDirs (s : Segment) (x : Face) : Set Face :=
  {v | v.1 ∈ s.directions x.1 ∧ ‖v.2‖ ≤ 1}

/-- Solution verification for the cylinder, and properties of the story. -/
class Mechanics : Prop where
  surface_Z (s : Segment) {x} : x ∈ s.flimsy.dom → ‖x.1.2‖ ≤ scalePowerNorm 0.2 →
    (surface s).Z x = ((x.1.2 - U * x.1.1 : 𝓡) : 𝓒)
  small {s : Segment} {c : State s.tile} {a} : c.Valid a →
    ‖height s c‖ ≤ Real.exp (-0.20)
  rad_sq {s : Segment} {c : State s.tile} {a} : c.Valid a →
    ∀ e, (rad s c a e) ^ 2 = 2 * c.wall.y a e
  forward {s c a q times region} : Background s c a q times region →
    Holds s c a region → Solved s c a q region (story s c a q)
  converse {s c a q times region S} : Background s c a q times region →
    Known s c a q region S → Holds s c a region ∧
      (page s).StoryEq (over s region) S (story s c a q)

  regular {s : Segment} {c : State s.tile} {a} {q : Side → TracePair s.tile} :
    c.Valid a → c.LayerOK → Ask s c.wall a →
    (∀ e, star (q e).pot = (q e).pot) → (∀ e, ‖(q e).pot‖ ≤ cost 10) →
    Regular s (story s c a q)
  sync {s s' : Segment} {c : State s.tile} {a} {c' : State s'.tile} {a'}
    {q : Side → TracePair s.tile} {q' : Side → TracePair s'.tile} {times} :
    IsOpen times → c.Valid a → c'.Valid a' →
    State.Sync times c c' → Base.Sync times a a' →
    (∀ e, Packet.Sync times (q e).pot (q' e).pot) →
    StorySync s s' times (story s c a q) (story s' c' a' q')
  disc (s : Segment) {c : 𝓡 → State s.tile} {a} {q : 𝓡 → Side → TracePair s.tile} :
    (∀ z, ‖z‖ < 1 → (c z).Valid (a z)) →
    Disc c → Disc a → (∀ e, Disc (fun z => (q z e).pot)) →
    Disc (fun z => story s (c z) (a z) (q z))

  rim_jet {s : Segment} {c : State s.tile} {a} : c.Valid a → Ask s c.wall a →
    ∀ q e, ∀ x ∈ s.skin.dom,
      JetBound s.skin.cap (rim s c a q e).h x (Real.exp (-0.30)) ∧
      (scalePowerNorm 0.09 ≤ ‖x.1.2‖ → JetBound (offDirs s x) (rim s c a q e).h x (Real.exp (-0.30)))

end Gauge
end HarmonicTransfer

end

end OAI.MathematicalPhysics.NavierStokes
