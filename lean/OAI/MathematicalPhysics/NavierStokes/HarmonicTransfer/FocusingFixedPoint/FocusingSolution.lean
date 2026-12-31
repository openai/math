module

public import OAI.MathematicalPhysics.NavierStokes.HarmonicTransfer.FocusingFixedPoint.Green
public import OAI.MathematicalPhysics.NavierStokes.HarmonicTransfer.Data
public import OAI.MathematicalPhysics.NavierStokes.HarmonicTransfer.QuietSolutionOnTimeSlabs
public import OAI.MathematicalPhysics.NavierStokes.HarmonicTransfer.Itin.PhaseAtlasesOnEachLane
public import OAI.MathematicalPhysics.NavierStokes.HarmonicTransfer.State
public import OAI.MathematicalPhysics.NavierStokes.HarmonicTransfer.Cubic
public import OAI.MathematicalPhysics.NavierStokes.HarmonicTransfer.TracesAtFlatCylinder


open OAI.Analysis.AsymptoticField.AnalyticDisc
open scoped OAI.Analysis.NormEstimates

namespace OAI.MathematicalPhysics.NavierStokes

@[expose] public noncomputable section

namespace HarmonicTransfer
open Analysis.AsymptoticField Memory Packet
open scoped FastPack
variable [Scale]

namespace FocusingFixedPoint

section Nominal

/-- The nominal continuum solution on the incoming slab. -/
class Nominal where
  nominal : AxisymmetricTransport.Sheet win.tile

export Nominal (nominal)

class NominalLaw [Nominal] [Challenge] [Vacuum] [Layout] [KPop] [DPop] [PadPop] :
    Prop where
  law : nominal.Law
  spec : nominal.Spec

/-- Agrees with the nominal continuum solution on E, at all points
of the common domain. -/
class NominalSync [Nominal] [AxisymmetricTransport] : Prop where
  sync : nominal.Sync Set.univ AxisymmetricTransport.emission

/-- Nominal estimates for joining at the incoming seam. -/
class NomExtra [Nominal] : Prop where
  del (b i) {x} : x ∈ win.slab.qSlab.dom →
    Pays (chart.boxQ x) (nominal.del b i) ‖P‖⁻¹
  del_seam (b i) {x} : x ∈ win.slab.qSlab.dom → ‖x.1.1.1‖ = ‖Dawn‖ →
    Pays (chart.boxQ x) (nominal.del b i) (scalePowerNorm (-0.0009))
  u_seam (b i) {x} : x ∈ win.slab.qSlab.dom → ‖x.1.1.1‖ = ‖Dawn‖ →
    Pays (chart.boxQ x) (nominal.u b i - nominal.v0 b i) (scalePowerNorm (-0.0019))
  oY_seam {x} : x ∈ win.slab.dom → ‖x.1‖ = ‖Dawn‖ →
    Pays (chart.box x) (2 * nominal.oY - 1) (scalePowerNorm (-0.0009))

/-!
## Incoming mass weights for Pre

The compact stripes are populated only over a bounded initial length, and
the fast stripes have an even shorter window. Except for tiny reserve/floor
terms we may keep these restrictions throughout focusing (and we're free
to weaken the bounds by windows slightly larger than needed).

Here `baseWeight` controls nominal mass including grating; `launchWeight`
the seam error entering Pre.
-/

open AxisymmetricTransport (banked padded)

/-- Two narrow speed peaks. -/
def Peaked (q : 𝓡) : Prop :=
  ‖q - 1‖ ≤ Real.exp (-0.139) ∨ ‖q - 2‖ ≤ Real.exp (-0.139)

/-- A liberal cutoff for either active population stripe. -/
def Arrival (b : Block) (i : Strip) (x : TZ) (q : 𝓡) : Prop :=
  (banked b i ∧ ‖x.2 - x.1 * q‖ ≤ ‖L0‖ ^ 2) ∨
  (padded b i ∧ ‖x.2 - x.1 * (P * q)‖ ≤ ‖L0‖ ^ 2)

open Classical in
def baseWeight (b : Block) (i : Strip) (x : TZ) (q : 𝓡) : ℝ :=
  if banked b i ∧ Peaked q ∧ ‖x.2 - x.1 * q‖ ≤ ‖L0‖ ^ 2 then Real.exp (-0.275)
  else if padded b i ∧ ‖x.2 - x.1 * (P * q)‖ ≤ ‖P‖ * ‖s1‖ then ‖S‖ / ‖P‖ ^ 2
  else 0

open Classical in
def launchWeight (b : Block) (i : Strip) (x : TZ) (q : 𝓡) : ℝ :=
  if Arrival b i x q then scalePowerNorm (-0.0003) else scalePowerNorm (-500)

/-- Very early times: fast energy concentration is overwhelming. -/
def Absent (t : 𝓡) : Prop := Real.exp (0.5 * Ex.L0) ≤ ‖t‖

/-- Region where we actually need precise stiffness. -/
def Focus (x : TZ) : Prop :=
  ‖x.1‖ ≤ Real.exp (0.01 * Ex.P) ∧
  ‖x.2‖ ≤ Real.exp (0.03 * Ex.P)

/-- Depth to end of block, with safeguard on upper endpoint. -/
def depth (y : 𝓡) : ℝ :=
  max ‖1 - y‖ yBand.radius

/-!
## Estimates needed of the nominal solution in Pre

Here `memBox` is the memory key, not generally plain.
-/

abbrev memBox [Layout] [LayoutBounds] (b : Block) (i : Strip) (x : TZYQ) :=
  chart.key (Itin.cyl b i) x

/-- Nominal height allowance, about K⁻³. -/
abbrev thin := Real.exp (-0.410)

namespace Baseline

structure Edge (d : AxisymmetricTransport.Sheet win.tile) (x : TZ) : Prop where
  iY : Pays (chart.box x) (2 * d.iY - 1) thin
  oY : Pays (chart.box x) (2 * d.oY - 1) thin
  iF : Pays (chart.box x) d.iF (thin * chart.τ x.1)
  oF : Pays (chart.box x) d.oF thin
  iF_seam : ‖x.1‖ = ‖Dawn‖ →
    Pays (chart.box x) d.iF (scalePowerNorm (-0.00122))
  oF_seam : ‖x.1‖ = ‖Dawn‖ →
    Pays (chart.box x) d.oF (scalePowerNorm (-0.0009))

structure Fluid (d : AxisymmetricTransport.Sheet win.tile)
    (b : Block) (i : Strip) (x : TZYQ) : Prop where
  Y : Pays (chart.boxQ x) (2 * d.Y b i - 1) thin
  u : Pays (chart.boxQ x) (d.u b i - d.v0 b i)
    (Real.exp (-11) / ‖x.1.1.1‖)
  slope : Pays (chart.boxQ x) (dz (d.Y b i)) (Real.exp (-2.4 * Ex.P))
  clear_slope : ¬Absent x.1.1.1 →
    Pays (chart.boxQ x) (dz (d.Y b i)) (thin * chart.τ x.1.1.1 / ‖P‖)
  clear_curvature : ¬Absent x.1.1.1 →
    Pays (chart.boxQ x) (dz (dz (d.Y b i)))
      (thin * (chart.τ x.1.1.1 / ‖P‖) ^ 2)

variable [PadPop] [Layout] [LayoutBounds]

/-- Nominal fast material bounds. On spin we allow the singular depth
profile. During the essential part of focusing it suffices to know
the cap profile up to a *relative* error, or better, with a small
absolute error when stiffness is negligible. -/
structure Heavy (d : AxisymmetricTransport.Sheet win.tile)
    (b : Block) (i : Strip) (x : TZYQ) : Prop where
  shade : b = .spin → Pays (memBox b i x) (d.m b i) (1 / depth x.1.2 / ‖P‖ ^ 2)
  quiet : Focus x.1.1 → Pays (memBox b i x) (dz (d.m b i)) (Real.exp (-2.4 * Ex.P))
  shape : Focus x.1.1 →
    ‖d.m b i 0 x - ((if b = .cap then stiff x.1.1.1 * qPad x.2 else 0) / P ^ 2 : 𝓡)‖ ≤
      max (Real.exp (-5)) (Real.exp (-0.010) * ‖stiff x.1.1.1‖) / ‖P‖ ^ 2

structure Law (d : AxisymmetricTransport.Sheet win.tile) : Prop where
  edge {x} : x ∈ win.slab.dom → Edge d x
  fluid (b i) {x} : x ∈ win.slab.qSlab.dom → Fluid d b i x
  mass (b i) {x} : x ∈ win.slab.qSlab.dom →
    Pays (memBox b i x) (d.m b i) (baseWeight b i x.1.1 x.2)
  heavy {b i x} : padded b i → x ∈ win.slab.qSlab.dom → Heavy d b i x

end Baseline

class NomFacts [PadPop] [Layout] [LayoutBounds] [Nominal] : Prop where
  baseline : Baseline.Law nominal

end Nominal

/-!
## Incoming data and variables for Pre

We distinguish

* `old` state: given on overlap with previous evolution, extended
  globally to Pre as a source of defects for the PDE;
* `new` state: to be solved, agreeing exactly at overlap, with defects
  smoothly cutting off. This allows a change of incidents and continuation
  through focusing.

All variables of the solution are packets (before playing).
Weights and atlases are specialized to the Pre window. Problems can be
tackled with additional input parameters such as a grating. We'll prove
dependence by discs on the raw PDE inputs alone.
-/

abbrev Lanelet := win.slab.Qpkt
abbrev Bulk := win.slab.Vol

/-- Prescribed offsets/incidents and thread force weight. -/
abbrev Anchor := ContinuationToEmission.Base win.tile × Bulk

set_option backward.isDefEq.respectTransparency false in
inductive SeedVar
  | m
  | u
  | l
  | wx
  | wa
deriving Fintype

/-- Layer variables: density, axial velocity, angular momentum,
and thread components. Corresponding q velocities vanish exactly.
Given also `X` and the anchor, they determine all cylinder variables
except raw gauge. -/
abbrev Seed := SeedVar → Bulk

abbrev Roots := Sea × Seed

/-- State data except raw gauge. -/
abbrev ProfileData := Anchor × Roots

/-- Solver inputs. -/
abbrev Wind := Anchor × Anchor × Bulk × Seed

class Solver where
  solve : Wind → Roots

export Solver (solve)

end FocusingFixedPoint

namespace FastPack

fast_stage FocusingFixedPoint.Bulk
fast_stage FocusingFixedPoint.Anchor
fast_stage FocusingFixedPoint.Seed
fast_stage FocusingFixedPoint.Roots
fast_stage FocusingFixedPoint.ProfileData
fast_stage FocusingFixedPoint.Wind

end FastPack

namespace FocusingFixedPoint

section

namespace Seed
abbrev mk (m u l wx wa : Bulk) : Seed
  | .m => m
  | .u => u
  | .l => l
  | .wx => wx
  | .wa => wa
end Seed

namespace ProfileData

variable (p : ProfileData)

abbrev anchor := p.1
abbrev base := p.1.1
abbrev weight := p.1.2
abbrev X := p.2.1
abbrev seed := p.2.2

abbrev m := p.seed .m
abbrev u := p.seed .u
abbrev l := p.seed .l
abbrev wx := p.seed .wx
abbrev wa := p.seed .wa

end ProfileData

variable [Nominal]

namespace Anchor

variable (a : Anchor)

abbrev base := a.1
abbrev weight := a.2

structure Fee (x : TZ) : Prop where
  y : Pays (chart.box x) (a.base.y - nominal.oY) (scalePowerNorm (-0.0003))
  f_inner : Pays (chart.box x) (a.base.f .inner - nominal.oF) (scalePowerNorm (-0.0012))
  f_outer : Pays (chart.box x) (a.base.f .outer - nominal.oF) (scalePowerNorm (-0.0009))
  f_pane : Pays (chart.box x) (pane (a.base.f .outer - nominal.oF)) (scalePowerNorm (-0.0012))
  p (e) : Pays (chart.box x) (a.base.p e) (scalePowerNorm (-0.0012))
  W (e) : Pays (chart.box x) (a.base.W e) (scalePowerNorm (-0.0012))

structure Good [Layout] [LayoutBounds] : Prop where
  real : star a = a
  fee {x} : x ∈ win.slab.dom → Fee a x
  weight (b i) {x} : x ∈ win.slab.qSlab.dom →
    Pays (memBox b i x) (a.weight b i) (scalePowerNorm (-2))

end Anchor

namespace Wind

variable (w : Wind)

abbrev back := w.1
abbrev front := w.2.1
/-- Invisible grating density to add to nominal; obeys
the same continuity equation. -/
abbrev boost := w.2.2.1
/-- Initial errors in incoming solution. -/
abbrev β := w.2.2.2

/-- Grating-corrected density. -/
def ground : Bulk := nominal.m + w.boost

def old : ProfileData :=
  (w.back, 0, Seed.mk w.ground nominal.u 0 0 1 + w.β)

def new [Solver] : ProfileData :=
  (w.front, solve w)

variable [Layout] [LayoutBounds]

structure Fee (b : Block) (i : Strip) (x : TZYQ) : Prop where
  boost : Pays (memBox b i x) (w.boost b i) (baseWeight b i x.1.1 x.2)
  m : Pays (memBox b i x) (w.β .m b i) (launchWeight b i x.1.1 x.2)
  u : Pays (memBox b i x) (w.β .u b i) (scalePowerNorm (-0.0014))
  l : Pays (memBox b i x) (w.β .l b i) (scalePowerNorm (-0.0014))
  wx : Pays (memBox b i x) (w.β .wx b i) (scalePowerNorm (-0.0003))
  wa : Pays (memBox b i x) (w.β .wa b i) (scalePowerNorm (-0.0003))

structure Good : Prop where
  back : w.back.Good
  front : w.front.Good
  real_boost : star w.boost = w.boost
  real_β : star w.β = w.β
  sync : w.back.base.Sync seam w.front.base
  weight (b i) : Packet.Sync seam (w.back.weight b i) (w.front.weight b i)
  boost_low (b i j) : Label.low j → w.boost b i j = 0
  boost_pad (b i) : AxisymmetricTransport.padded b i → w.boost b i = 0
  continuity (b i) :
    dt (w.boost b i) + dz (w.boost b i * nominal.u b i) = 0
  fee (b i) {x} : x ∈ win.slab.qSlab.dom → Fee w b i x

end Wind

end

/-!
## Recipe for cylinder states in Pre

We organize the formulas both before and after playing packets. The output
is a cylinder state as in `ContinuationToEmission.State`. In particular this fixes the recipe
turning incoming solution data into cylinder inputs for the seam.

`wall` and `state` leave a free argument for the raw pressure gauge.
Regardless of that argument, the inner surface pressure is exactly
the one from vacuum.
-/

open ContinuationToEmission

abbrev stageDeck : Deck win.tile.physS.qSlab win.slab.qSlab :=
  (win.tile.deckS.prod yBand.tile).prod win.slab.qBand.tile

abbrev play : Lanelet →L[𝓒] StripFld win.tile := stageDeck.play

namespace ProfileData

variable (p : ProfileData)

/-- Total mass/area. -/
def N := totalV p.m

/-- Total axial momentum. -/
def J := totalV (p.m * p.u)

/-- Partial wall state, enough for all vacuum quantities. -/
def edge : Wall win.tile :=
  Wall.mk p.X p.N p.J 0 0 0

abbrev y := p.edge.y p.base
abbrev f := p.edge.f p.base

/-- Through-layer area (radius squared over two). -/
def Y : Bulk :=
  liftV (p.y .inner) + mount p.m

def inv : Bulk := fun b i => Ring.inverse (2 * p.Y b i)

/-- Angular velocity. -/
def v : Bulk := fun b i => p.l b i * p.inv b i

/-- Material derivative. -/
def D (b : Block) (i : Strip) (r : Lanelet) : Lanelet :=
  dt r + p.u b i * dz r + p.v b i * da r

/-- Derivative along thread. -/
def along (b : Block) (i : Strip) (r : Lanelet) : Lanelet :=
  p.wx b i * dz r + p.wa b i * da r

def slope : Bulk := fun b i => p.along b i (p.Y b i)

/-- Squared length of thread vector. -/
def square : Bulk := fun b i =>
  p.slope b i ^ 2 * p.inv b i + p.wx b i ^ 2 + 2 * p.Y b i * p.wa b i ^ 2

/-- Inverse square root, branch near one. -/
def k : Bulk := fun b i =>
  Cub.sqrt (Ring.inverse (p.square b i))

/-- Stress acceleration, radial per radius. -/
def forceR : Bulk := fun b i =>
  let h := p.slope b i * p.inv b i
  p.weight b i * (p.along b i (p.k b i * h) +
    p.k b i * h ^ 2 - p.k b i * p.wa b i ^ 2)

/-- Stress acceleration, axial. -/
def forceZ : Bulk := fun b i =>
  p.weight b i * p.along b i (p.k b i * p.wx b i)

/-- Stress torque. -/
def forceA : Bulk := fun b i =>
  p.weight b i * p.along b i (2 * p.Y b i * p.k b i * p.wa b i)

/-- Radial acceleration minus stress, per radius. -/
def net : Bulk := fun b i =>
  let h := p.D b i (p.Y b i)
  p.D b i h * p.inv b i - (h * p.inv b i) ^ 2 - p.v b i ^ 2 - p.forceR b i

/-- Through-pressure increment density. -/
def g : Bulk := fun b i => -(p.m b i * p.net b i)

/-- Total through-pressure increment. -/
def G := totalV p.g

def field : LayerVar → Bulk
  | .u => p.u
  | .v => p.v
  | .w => 0
  | .m => p.m
  | .Y => p.Y
  | .wx => p.wx
  | .wa => p.wa
  | .wq => 0
  | .k => p.k
  | .weight => p.weight

variable [Vacuum]

abbrev pressure := p.edge.pressure p.base

/-- Outer pressure discrepancy (layer minus vacuum). -/
def gap := p.pressure .inner + red p.G - p.pressure .outer

def wall (R : Sea) : Wall win.tile :=
  Wall.mk p.X p.N p.J p.G (p.pressure .inner) R

def state (R : Sea) : State win.tile :=
  (p.wall R, fun j b i => play (p.field j b i))

theorem wall_y (R e) : (p.state R).wall.y p.base e = p.y e := by
  have X : (p.state R).wall.X = p.edge.X := rfl
  have N : (p.state R).wall.N = p.edge.N := rfl
  cases e
  · simp only [y, Wall.y, X, N]
  · simp only [y, Wall.y, X]

theorem wall_f (R e) : (p.state R).wall.f p.base e = p.f e := by
  have X : (p.state R).wall.X = p.edge.X := rfl
  have N : (p.state R).wall.N = p.edge.N := rfl
  have J : (p.state R).wall.J = p.edge.J := rfl
  simp only [f, Wall.f, X, N, J, wall_y, y]

theorem wall_pressure (R e) : (p.state R).wall.pressure p.base e = p.pressure e := by
  simp only [pressure, Wall.pressure, wall_y, wall_f, y, f]

theorem state_gap (R) : (p.state R).wall.gap p.base = p.gap := by
  have G : (p.state R).wall.G = p.G := rfl
  simp only [Wall.gap, wall_pressure, G, gap]

theorem state_pressure (R) :
    (p.state R).wall.iPress = (p.state R).wall.pressure p.base .inner :=
  (wall_pressure p R _).symm

theorem state_noDrift (R b i) : ((p.state R).motion b i).w = 0 := play.map_zero

theorem state_noWq (R b i) : ((p.state R).thread b i).wq = 0 := play.map_zero

end ProfileData

/-!
## What the Pre solver proves

Given incoming cylinder data through `Overlap` and a little beyond
(`Adjacent`), we work with its extension to the whole window to define
equation defects; they propagate only from `Adjacent`, vanishing
identically after that time. Hence the assertions about the PDE are

* conditional transfer of the pressure defect, for the raw witnesses;
* conditional transfer of the equations at physical points;
* exact solution everywhere after `Adjacent`.

We also assert various rate and size estimates and disc dependence.
-/

/-- Rough size bound, more than enough even for fast material. -/
abbrev roof := scalePowerNorm 0.000002

/-- Small disturbance bound, for feeding the emission problem. -/
abbrev hush := scalePowerNorm (-0.00001)

variable [Vacuum]

section

variable [Layout]
open ThroughLayer

/-- Focused physical estimates on the layer and gauge symbols.
These supply hypotheses for cylinder mechanics, the raw potential gauge,
and far-field analysis. For actual velocity in the vacuum, the weaker
primitive bound on outer angular means is harmless, see 'flat' estimates. -/
structure Merit (p : ProfileData) : Prop where
  layer (R) : (p.state R).LayerOK
  rate (R) : (p.state R).LayerRate
  before (R) : (p.state R).Before
  gauge (R) : Gauge.Symbol .pre R (cost 2) → Gauge.Ask .pre (p.wall R) p.base
  flat (R e) {x} : x ∈ win.slab.dom →
    Pays (chart.box x) ((p.wall R).flat p.base e) thin
  flat_inner (R) {x} : x ∈ win.slab.dom →
    Pays (chart.box x) ((p.wall R).flat p.base .inner) (thin * chart.τ x.1)
  flat_pane (R e) {x} : x ∈ win.slab.dom →
    Pays (chart.box x) (pane ((p.wall R).flat p.base e)) (thin * chart.τ x.1)

end

namespace ProfileData

/-- Bookkeeping in both representations: packet and after playing. -/
structure Fit (p : ProfileData) : Prop where
  field (j) : star (p.field j) = p.field j
  wall : star (p.wall 0) = p.wall 0
  valid (R) : (p.state R).Valid p.base
  moments (R) : (p.state R).Moments
  area (R) :
    (p.state R).Y = ContinuationToEmission.area (p.y .outer) (p.state R).m
  momentum (R b i) :
    2 * (p.state R).Y b i * ((p.state R).motion b i).v = play (p.l b i)
  unit (R b i) :
    ((p.state R).stressRes b i).k = 0

variable [Layout] [LayoutBounds] [Nominal]

structure Surface (p : ProfileData) (x : TZ) : Prop where
  wall (j) : Pays (chart.box x) (p.wall 0 j) roof
  X : Pays (chart.box x) p.X hush
  ip : Pays (chart.box x) (p.pressure .inner - nominal.ip) hush

structure Interior (p : ProfileData) (ground : Bulk) (b : Block) (i : Strip) (x : TZYQ) :
    Prop where
  field (j) : Pays (memBox b i x) (p.field j b i) roof
  dm : Pays (memBox b i x) (p.m b i - ground b i) hush
  du : Pays (memBox b i x) (p.u b i - nominal.u b i) (hush / ‖x.1.1.1‖)
  v : Pays (memBox b i x) (p.v b i) (hush / ‖x.1.1.1‖)
  wx : Pays (memBox b i x) (p.wx b i) hush
  wa : Pays (memBox b i x) (p.wa b i - 1) hush

/-- Trial bookkeeping, physical layer and gauge estimates, and
packet estimates towards the emission handoff. -/
structure Mark (p : ProfileData) (ground : Bulk) : Prop extends p.Fit, Merit p where
  surface {x} : x ∈ win.slab.dom → p.Surface x
  interior (b i) {x} : x ∈ win.slab.qSlab.dom → p.Interior ground b i x

/-- Disc dependence of derived fields. -/
structure Plays (p : 𝓡 → ProfileData) : Prop where
  field (j) : Disc (fun z => (p z).field j)
  wall (R : 𝓡 → Sea) : Disc R → Disc (fun z => (p z).wall (R z))
  state (R : 𝓡 → Sea) : Disc R → Disc (fun z => (p z).state (R z))

end ProfileData

variable [Solver] [Nominal]

/-- Conditional transfer of compatibility and of local equations. -/
structure Transfer (w : Wind) (R : Sea) : Prop where
  sync : State.Sync seam (w.old.state R) (w.new.state (cut * R))
  conforms : Packet.Sync join w.old.gap (red R) →
    (w.new.state (cut * R)).Conforms w.front.base
  region (s : Set TZ) :
    (w.old.state R).Local w.back.base (s ∩ Prod.fst ⁻¹' join) →
    (w.new.state (cut * R)).Local w.front.base s
  exact_new : (w.new.state (cut * R)).Exact w.front.base joinᶜ

variable [Layout] [LayoutBounds]

/-- Solver specification on good incoming data. -/
class IsFocusingSolution : Prop where
  rig : RigOn solve {w | w.Good}
  old {w : Wind} : w.Good → w.old.Mark w.ground
  new {w : Wind} : w.Good → w.new.Mark w.ground
  current {w : Wind} : w.Good →
    ∀ {x}, x ∈ win.slab.dom → ‖x.1‖ = ‖Dawn‖ →
    Pays (chart.box x) (nominal.oF + ContinuationToEmission.current w.old.N w.old.J)
      (scalePowerNorm (-0.00122))
  transfer {w : Wind} : w.Good → ∀ R, Transfer w R
  plays_old {w : 𝓡 → Wind} : Disc w → (∀ z, ‖z‖ < 1 → (w z).Good) →
    ProfileData.Plays (fun z => (w z).old)
  plays_new {w : 𝓡 → Wind} : Disc w → (∀ z, ‖z‖ < 1 → (w z).Good) →
    ProfileData.Plays (fun z => (w z).new)

end FocusingFixedPoint
end HarmonicTransfer

end

end OAI.MathematicalPhysics.NavierStokes
