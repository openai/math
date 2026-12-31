module

public import OAI.MathematicalPhysics.NavierStokes.HarmonicTransfer.ReadingJetsThroughBore
public import OAI.MathematicalPhysics.NavierStokes.HarmonicTransfer.StageRelease
public import OAI.MathematicalPhysics.NavierStokes.HarmonicTransfer.Survey
public import OAI.MathematicalPhysics.NavierStokes.HarmonicTransfer.State
public import OAI.MathematicalPhysics.NavierStokes.HarmonicTransfer.TracesAtFlatCylinder
public import OAI.MathematicalPhysics.NavierStokes.HarmonicTransfer.SheetCirculationService


open OAI.Analysis.AsymptoticField.AnalyticDisc
open scoped OAI.Analysis.NormEstimates

namespace OAI.MathematicalPhysics.NavierStokes

@[expose] public noncomputable section

namespace HarmonicTransfer

open Analysis.AsymptoticField Packet
open scoped FastPack Pointwise


section

variable [Scale]

abbrev VacuumFeedback.Shore := (Side → Skt × Skt × Skt × Skt) × Skt × Skt

namespace FastPack

fast_stage VacuumFeedback.Shore

end FastPack

namespace VacuumFeedback.Shore

abbrev dy (a : Shore) (e : Side) := (a.1 e).1
abbrev df (a : Shore) (e : Side) := (a.1 e).2.1
abbrev p (a : Shore) (e : Side) := (a.1 e).2.2.1
abbrev w (a : Shore) (e : Side) := (a.1 e).2.2.2
abbrev ip (a : Shore) := a.2.1
abbrev jump (a : Shore) := a.2.2

abbrev radius : ℝ := Real.exp (-5e32)

/-- Inputs are tiny singly; no pair assumption here. -/
structure Admissible (u : Width) (a : Shore) : Prop where
  dy (e) : Pale u (a.dy e) radius
  df (e) : Pale u (a.df e) radius
  p (e) : Pale u (a.p e) radius
  w (e) : Pale u (a.w e) radius
  ip : Pale u a.ip radius
  jump : Pale u a.jump radius

/-- Special case without incident field or seam pressures. -/
structure DryStart (a : Shore) : Prop where
  dy (e) : Silent (a.dy e)
  df (e) : Silent (a.df e)
  p (e) : a.p e = 0
  w (e) : a.w e = 0
  ip : a.ip = 0
  jump : Silent a.jump

variable [AxisymmetricTransport] [Vacuum] (a : Shore) (s : Scene)

def y : Side → Skt
  | .inner => AxisymmetricTransport.iY + s.diY + a.dy .inner
  | .outer => s.oY + a.dy .outer

def preFlux : Side → Skt
  | .inner => AxisymmetricTransport.iF + s.iF + a.df .inner
  | .outer => s.oF + a.df .outer

def f (e : Side) : Skt := a.preFlux s e + ExteriorPotential.incCorr (a.y s e) (a.p e) (a.w e)

def pr (e : Side) : Skt := ExteriorPotential.fullPressure e (a.y s e) (a.f s e) (a.p e) (a.w e)

/-- Updated inner pressure correction: pay the virtual pressure change
plus the correction `a.ip` against the actual change. -/
def inner : Skt :=
  a.pr s .inner - AxisymmetricTransport.ip - ExteriorPotential.pressure .inner s.engine.iY s.iF - a.ip

/-- Updated outer pressure correction. Here account also for the
jump correction. -/
def outer : Skt :=
  a.pr s .outer - ExteriorPotential.pressure .outer s.oY s.oF - a.ip - a.jump

/-- Updated jet correction, excluding the target adjustment itself. -/
def jet [Meters] [Capacity] : Cap.Goal := fun l =>
  readProbe l (ExteriorPotential.cvt .inner s.engine.iY s.iF) -
    readProbe l (ExteriorPotential.cvt .inner (a.y s .inner) (a.f s .inner))

/-- Actual sizes. Also the comparisons needed for velocity checks:
with virtual vacuum on the inside, and quiet on the outside. -/
structure Covers (u : Width) (s : Scene) (Y F : Side → Skt) : Prop where
  y (e) : Pale u (Y e - ExteriorPotential.half) (Real.exp (-0.30))
  f (e) : Pale u (F e) 1
  inner_y : Pale u (Y .inner - s.engine.iY) (Real.exp (-1e12))
  inner_f : Pale u (F .inner - s.iF) (Real.exp (-1e12))
  outer_y : Pale u (Y .outer - AxisymmetricTransport.oY) (Real.exp (-1e5))
  outer_f : Pale u (F .outer - AxisymmetricTransport.oF) (Real.exp (-1e5))

structure Sound (u : Width) (a : Shore) (s : Scene) : Prop
    extends Covers u s (a.y s) (a.f s) where
  silence : a.DryStart → Silent (a.inner s) ∧ Silent (a.outer s)
  f_dry : a.DryStart → ∀ e, a.f s e = a.preFlux s e
  pr_dry : a.DryStart → ∀ e, a.pr s e = ExteriorPotential.pressure e (a.y s e) (a.f s e)

lemma Sound.valid {u} {a : Shore} {s} (h : Sound u a s) (e) : ExteriorPotential.Valid (a.y s e) :=
  (h.y e).norm

variable [Meters] [Capacity] [Challenge]

structure Works (a : Duo Shore) (s : Duo Scene) : Prop where
  sound (i : World) : Sound i.width (a i) (s i)
  inner : Clear (emissionTimescale • fun i => (a i).inner (s i)) Source.rad
  outer : Clear (emissionTimescale • fun i => (a i).outer (s i)) Source.rad
  jet : (emissionTimescale • fun i => (a i).jet (s i)) ∈
    duoSet (fun w => cpowN (-1e23) • Cap.goalBox w)

/-- All relevant outputs map families of discs to discs. -/
structure MapsDisc (a : 𝓡 → Duo Shore) (s : 𝓡 → Duo Scene) : Prop where
  y (i e) : Disc (fun z => (a z i).y (s z i) e)
  f (i e) : Disc (fun z => (a z i).f (s z i) e)
  pr (i e) : Disc (fun z => (a z i).pr (s z i) e)
  inner : Disc (fun z i => (a z i).inner (s z i))
  outer : Disc (fun z i => (a z i).outer (s z i))
  jet : Disc (fun z i => (a z i).jet (s z i))

end VacuumFeedback.Shore

end


variable [Scale]

/-- Additive corrections to join at the early seam. -/
abbrev VacuumFeedback.Repair := Skt × Skt × (Block → Strip → Motion)

/-- Transported thread and the weight multiplying its curvature force. -/
abbrev VacuumFeedback.Warp := (Block → Strip → FiberEquations.Thread PhysQ) × physS.FVol

namespace FastPack

fast_stage VacuumFeedback.Repair
fast_stage VacuumFeedback.Warp

end FastPack

namespace VacuumFeedback

abbrev Repair.X (h : Repair) := h.1
abbrev Repair.ip (h : Repair) := h.2.1
abbrev Repair.motion (h : Repair) := h.2.2

abbrev Repair.radius : ℝ := Real.exp (-1e38)

/-- Allowed layer repairs. No change of q velocity. -/
structure Repair.Good (h : Repair) : Prop where
  X : Pale .wide h.X Repair.radius
  ip : Pale .wide h.ip Repair.radius
  u (b i) : TrackFit .wide (track b i) (h.motion b i).u Repair.radius
  v (b i) : TrackFit .wide (track b i) (h.motion b i).v Repair.radius
  w (b i) : (h.motion b i).w = 0
  m (b i) : TrackFit .wide (track b i) (h.motion b i).m Repair.radius

abbrev Warp.thread (t : Warp) := t.1
abbrev Warp.weight (t : Warp) := t.2

/-- Thread and weight estimates, as will be available from the string solution.
The update itself doesn't need the transport equations. -/
structure Warp.Good (t : Warp) : Prop where
  bound (b i) : SheetCirculation.ThreadOK b i (t.thread b i)
  weight (b i) : TrackFit .wide (track b i) (t.weight b i) (Real.exp (-1e39))

/-- Base close to nominal. -/
structure Shallow [AxisymmetricTransport] (a : ContinuationToEmission.Base timeTile) : Prop where
  y : Pale .wide (a.y - AxisymmetricTransport.oY) Repair.radius
  f (e) : Pale .wide (a.f e - AxisymmetricTransport.oF) Repair.radius
  p (e) : Pale .wide (a.p e) Repair.radius
  W (e) : Pale .wide (a.W e) Repair.radius

variable [Capacity]

/-- Extra jet target. -/
def Minor (g : Cap.Goal) : Prop :=
  ‖g‖ ≤ Real.exp (-1e34) ∧ ∀ l, Cap.Slow .wide (g l)

variable [Challenge] [AxisymmetricTransport] [Vacuum] [Spool] [Release]

section

variable (x : Source) (a : ContinuationToEmission.Base timeTile) (h : Repair) (t : Warp)

def X : Skt := (x.s .wet).Xw + h.X

def motion (b : Block) (i : Strip) : Motion :=
  x.l .wet b i + h.motion b i

/-- Provisional layer area. -/
def Y : physS.FVol :=
  ContinuationToEmission.area (a.y + red (X x h)) (fun b i => (motion x h b i).m)

/-- Provisional reduced pressure on the bore. -/
def iPress : Skt := AxisymmetricTransport.ip + (x.s .wet).bore + h.ip

/-- Pressure mismatch (raw), as a defect in the gap equation. -/
def R : Skt := -(x.s .wet).raw

/-- Provisional cylinder, after threading. -/
def finish : ContinuationToEmission.State timeTile :=
  ContinuationToEmission.State.mk (.mk (X x h)
    (Micro.total (fun b i => (motion x h b i).m))
    (Micro.total (fun b i => (motion x h b i).j))
    (Micro.total (fun b i =>
      ContinuationToEmission.increment (motion x h b i) (t.thread b i) (Y x a h b i) (t.weight b i)))
    (iPress x h) (R x))
    (motion x h) t.thread (Y x a h) t.weight

variable (c : ContinuationToEmission.State timeTile)

/-- Residual-driven update in broad world. The new marks are pure forces. -/
def newMarks : Marks := fun b i =>
  ((0, 0), (x.marks .wet b i).force - c.res b i)

def newInner : Skt :=
  x.ip .wet + ((c.wall.pressure a .inner - c.wall.iPress) - red c.wall.R)

def newOuter : Skt :=
  x.op .wet + ((c.wall.pressure a .outer - red c.wall.G) - c.wall.iPress)

variable [Meters]

def virtualRead : Cap.Goal := fun l =>
  readProbe l (ExteriorPotential.cvt .inner (x.s .wet).engine.iY (x.s .wet).iF)

def actualRead : Cap.Goal := fun l =>
  readProbe l (ExteriorPotential.cvt .inner (c.wall.y a .inner) (c.wall.f a .inner))

def newJet (g : Cap.Goal) : Cap.Goal := virtualRead x - actualRead a c + g

/-- Final feedback update. Narrow world: just the vacuum shim. -/
def update (g : Cap.Goal) : Source :=
  let c := finish x a h t
  let d := x.s .dry
  (World.split 0 (newMarks x c),
   World.split (Shore.inner 0 d) (newInner x a c),
   World.split (Shore.outer 0 d) (newOuter x a c),
   World.split (Shore.jet 0 d) (newJet x a c g))

end

omit [AxisymmetricTransport] [Vacuum] in
lemma motion_w (x : Source) {h : Repair} (hh : h.Good) (b i) :
    (motion x h b i).w = (x.l .wet b i).w :=
  add_eq_left.mpr (hh.w b i)

/-- Coarse global bounds for provisional state, needed also to
recover moments locally in time. -/
structure Safe (a : ContinuationToEmission.Base timeTile)
    (c : ContinuationToEmission.State timeTile) : Prop where
  valid : c.Valid a
  moments : c.Moments
  N : Macro .wide c.wall.N
  J : Macro .wide c.wall.J
  G : Gauge.Wide c.wall.G (ThroughLayer.cost 0.002)
  R : Gauge.Wide c.wall.R (ThroughLayer.cost 2)
  layer (j b i) : TrackFit .wide (track b i) (c.field j b i) (Real.exp 1e36)
  silent_R : Silent c.wall.R

end VacuumFeedback

namespace ContinuationToEmission

variable [Vacuum] [Layout]

/-- Some additional information at emission. -/
structure Last (e : State timeTile) (b : Base timeTile) : Prop where
  conforms : e.Conforms b
  global_law : e.Local b Set.univ
  layer : e.LayerOK
  rate : e.LayerRate
  gauge : Gauge.WideAsk e.wall b
  brake : e.Brake
  safe : VacuumFeedback.Safe b e

end ContinuationToEmission

namespace VacuumFeedback

variable [Capacity] [Challenge] [AxisymmetricTransport] [Vacuum] [Spool] [Release] [Meters] [Layout]

abbrev Close (x : Source) (a : ContinuationToEmission.Base timeTile)
    (c : ContinuationToEmission.State timeTile) :=
  Shore.Covers .wide (x.s .wet) (c.wall.y a) (c.wall.f a)

structure Ready (x : Source) (a : ContinuationToEmission.Base timeTile) (h : Repair) : Prop where
  area (b i) : SheetCirculation.AreaOK b i (Y x a h b i)
  close {t : Warp} : t.Good → Close x a (finish x a h t)
  safe {t : Warp} : t.Good → Safe a (finish x a h t)
  strict {t : Warp} : t.Good →
    let c := finish x a h t
    c.Exact a {s | Early s} → Silent (c.wall.gap a) →
    ∀ {g}, Minor g → (emissionTimescale • update x a h t g).Good
  solves {t : Warp} {g} : t.Good → x = update x a h t g →
    let c := finish x a h t
    (∀ b i, c.stressRes b i = 0) →
      ContinuationToEmission.Last c a ∧ actualRead a c = virtualRead x - x.jet .wet + g

/-- Analytic dependence; inputs and outputs in the same order as they are
computed in the through-construction. -/
structure MapsDisc (x : 𝓡 → Source)
    (a : 𝓡 → ContinuationToEmission.Base timeTile) (h : 𝓡 → Repair) : Prop where
  motion (b i) : Disc (fun z => motion (x z) (h z) b i)
  Y : Disc (fun z => Y (x z) (a z) (h z))
  finish {t : 𝓡 → Warp} : Disc t → (∀ z, ‖z‖ < 1 → (t z).Good) →
    Disc (fun z => finish (x z) (a z) (h z) (t z))
  update {t : 𝓡 → Warp} {g : 𝓡 → Cap.Goal} :
    Disc t → (∀ z, ‖z‖ < 1 → (t z).Good) → Disc g →
      Disc (fun z => update (x z) (a z) (h z) (t z) (g z))

structure Inputs (x : Source) (a : ContinuationToEmission.Base timeTile) (h : Repair) : Prop where
  good : x.Good
  shallow : Shallow a
  repair : h.Good

class API : Prop where
  ready {x a h} (p : Inputs x a h) : Ready x a h
  disc {x : 𝓡 → Source} {a} {h : 𝓡 → Repair}
    (dx : Disc x) (da : Disc a) (dh : Disc h)
    (hi : ∀ z, ‖z‖ < 1 → Inputs (x z) (a z) (h z)) :
    MapsDisc x a h

end VacuumFeedback

end HarmonicTransfer

end

end OAI.MathematicalPhysics.NavierStokes
