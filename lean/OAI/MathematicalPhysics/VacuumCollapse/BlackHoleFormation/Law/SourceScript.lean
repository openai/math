module
public import OAI.MathematicalPhysics.VacuumCollapse.BlackHoleFormation.Law.Cue
public import OAI.MathematicalPhysics.VacuumCollapse.BlackHoleFormation.Core.LawSourceCandidate
public import OAI.MathematicalPhysics.VacuumCollapse.BlackHoleFormation.Core.Emit.Spec
public import OAI.MathematicalPhysics.VacuumCollapse.SmoothBranching.Geometry.Sheet.Bridge

/-!
# Contracts: composing and performing

An internal interface for assembling the Law promises.

* Score design: the turn functional and a deep reprise.
* Composition: existence of a common cue for payoff, from
  successful performance, geometry and statistics.
* Daylight: the emitter (I-side) part of the promise.
* Rhythm test: how the calibration hypothesis at one
  station plays out in nearby windows.
-/

namespace OAI.MathematicalPhysics.VacuumCollapse.BlackHoleFormation.Law

set_option autoImplicit false

@[expose] public section
noncomputable section

open SmoothBranching

open Filter Set SmoothBranching.Graph
open scoped Topology ContDiff Matrix.Norms.Elementwise
open SmoothBranching.ADS.Star (Core)

/-!
## The turn functional

Evaluated on a translated window or a station. Based only on metric
and radial graph; no label data. It reads out angle and price for any
step, with the angular argument radially normalized.

We will use

* continuity under smooth convergence;
* an exponential-error version of continuity;
* conformal invariance, so that even exponential metric drift is
  invisible to this functional;
* compatibility with a core's horizon labels when reading out on
  an actual window.
-/

/-- Inputs for the turn functional. -/
structure Ticker extends RadGraph where
  g : V 4 → Mat 4 4

namespace Ticker

variable (a : Ticker)

def defect (q : ℝ × V 3) : ℝ := speed a.g (a.jet q)
def field (q : ℝ × V 3) : V 3 := angular a.g (a.jet q)
def rate (q : ℝ × V 3) : ℝ := alpha a.g (a.jet q)
def go (t s : ℝ) (x : V 3) : V 3 := (odeC a.field).flow t (angle x) s
def fee (t s : ℝ) (x : V 3) : ℝ := ∫ u in t..s, a.rate (u, a.go t u x)

/-- Step from `t` to `s`. -/
def ticket (p : ℝ × ℝ × V 3) : V 3 × ℝ :=
  (a.go p.1 p.2.1 p.2.2, a.fee p.1 p.2.1 p.2.2)

/-- Unbounded windows; for convergence we require this on the limit only. -/
structure Regular : Prop where
  sliced (p : V 4) : Sliced (a.g p)
  cd : ContDiff ℝ 4 a.g
  reg : a.Reg 4 univ

/-- Ticker convergence. -/
structure RegularLimit {ι : Type} (l : Filter ι) (b : ι → Ticker) : Prop extends a.Regular where
  metric (p) : TendsCAt 4 l (fun i => (b i).g) a.g p
  radius (q : ℝ × V 3) (hq : rad q.2 = 1) : TendsCAt 4 l (fun i => (b i).r) a.r q

def ofCore (c : Core) : Ticker := ⟨c.h.toRadGraph, c.ge⟩

/-- Ticker `b` at offset `w` (window t = 0 corresponds to original t = w). -/
structure Window (w : ℝ) (b : Ticker) : Prop where
  conformal (p : V 4) : ∃ v > (0:ℝ), b.g p = v • a.g (p + tx w 0)
  radius (q : ℝ × V 3) : a.r (q + (w,0)) = b.r q

end Ticker

/-- Amplification weight at depth `n`. -/
def boost (c : ℝ) (n : ℕ) : ℝ := Real.exp (c * n)

/-- Decay of a perturbation in a weighted smooth topology. -/
def Fading {E F : Type} [NormedAddCommGroup E] [NormedSpace ℝ E]
    [NormedAddCommGroup F] [NormedSpace ℝ F]
    (k : ℕ∞ω) (c : ℝ) (f : ℕ → E → F) (f₀ : E → F) (x : E) : Prop :=
  TendsCAt k atTop (fun n => boost c n • (f n - f₀)) 0 x

namespace Ticker

structure SwiftLimit (a : Ticker) (b : ℕ → Ticker) : Prop
    extends a.RegularLimit atTop b where
  fastMetric : ∃ c > 0, ∀ p, Fading 4 c (fun n => (b n).g) a.g p
  fastRadius : ∃ c > 0, ∀ q : ℝ × V 3, rad q.2 = 1 →
    Fading 4 c (fun n => (b n).r) a.r q

end Ticker

/-!
## Score and performance

This is an intermediate interface for constructing a payoff.

* `Score` carries what to *share* across launches: one short turn
  duration and a (possibly very large) number of turns in a stride,
  deep limiting fields, a target and polar disk.
* `Plays` is for actual cores: exponential convergence to this
  limit, and also rhythm conditions. These will be tested already
  at the base station in calibration. They hold even on the shallow
  turns, handy when examining shadowing partners and the
  possible never-entering labels.

Turns and fees use the **backward** time direction in E, from the
fold toward the singularity. Angular arguments are unit vectors or,
in disk coordinates, points in the unit disk.
-/

section
open Stat Core.Toll

/-- Short-beat calibration parameters. -/
structure Motif where
  target : Stat.Target
  tune : Core.Tune
  dt : ℝ
  /-- Radius of northern disk. -/
  d : ℝ
  /-- Southern cap threshold in last coordinate. -/
  b : ℝ

def Motif.A (m : Motif) := m.tune.χ * m.dt

/-- Score shared across performances. -/
structure Score extends Motif where
  k : ℕ
  ρ : ℝ
  decay : ℝ
  limit : Ticker

def high (d : ℝ) : ℝ := √(1 - d^2)

def north (d : ℝ) (y : V 2) : V 3 := cap (d • y)

def read (d : ℝ) (x : V 3) : V 2 := d⁻¹ • row x

def polarTurn (β d : ℝ) (a : Ticker) (t u : ℝ) : Turn (V 2) where
  go y := read d (a.go t u (north d y))
  cost y := a.fee t u (north d y) / β

/-- Hypotheses for a single turn of the actual performance.

* It plays well with the target game in the disk.
* Outside a southern cap, each step gains latitude or is safely
  inside the northern disk.
* The southern cap contracts for a reversed step.
* Pulse gain beats angle expansion.
-/
structure Accent (m : Motif) (δ : ℝ) (a : Ticker) (t u : ℝ) : Prop where
  disk : ∃ r, (polarTurn m.tune.β m.d a t u).Near m.target.turn (m.target.tol / 2 - δ) r
  rises {x} : rad x = 1 → m.b ≤ x 2 →
    min (x 2) (high m.d) + δ ≤ (a.go t u x) 2
  repels {x y} : rad x = 1 → rad y = 1 → x 2 ≤ m.b → y 2 ≤ m.b →
    dist (a.go u t x) (a.go u t y) ≤ dist x y / 2
  fee {x} : rad x = 1 → a.fee t u x ∈ Icc (0.9 * m.A) (1.1 * m.A)
  lip {x y} : rad x = 1 → rad y = 1 →
    dist (a.go t u x) (a.go t u y) ≤ Real.exp (a.fee t u x / 10) * dist x y

namespace Score

variable (s : Score)

def duration := s.k * s.dt

def beat (j : ℕ) := -(j * s.dt)

def drive (a : Ticker) : Drive (V 2) :=
  fun j => polarTurn s.tune.β s.d a (s.beat j) (s.beat (j+1))

/-- Actual window at offset `seam c n`, with length unit
`exp (b + s.ρ * seam c n)`. -/
def window (c : Core) (b : ℝ) (n : ℕ) : Ticker where
  g := Coord.window c.ge (seam c n) (Real.exp b * unit s.ρ c n)
  r := rWin c n

structure Valid : Prop where
  dt : 0 < s.dt
  k : 0 < s.k
  rate : s.ρ ∈ Icc (0.8:ℝ) 1.2
  valid : s.tune.Valid s.dt
  large : 1000000 < s.A
  d : s.d ∈ Ioo (0:ℝ) (1/2)
  b : s.b ∈ Ioo (-1:ℝ) (-1/2)
  room (t x) : rad x = 1 → s.limit.r (t,x) ∈ Ioo World.rim World.stop
  metric (p) : s.limit.g (p + tx s.duration 0) =
    Real.exp (2 * s.ρ * s.duration) • s.limit.g p
  radius : Function.Periodic s.limit.r (s.duration, 0)

/-- The deep match. -/
structure Match (c : Core) : Prop extends s.Valid where
  time : c.T = s.duration
  decay : c.decay = s.decay
  deep : ∃ b, s.limit.SwiftLimit (s.window c b)

/-- Played in rhythm, and converging to the score. -/
structure Plays (c : Core) : Prop extends s.Match c where
  market : Market s.ρ c
  cadence : ∃ δ > 0, ∀ j, Accent s.toMotif δ
    (Ticker.ofCore c) (s.beat j) (s.beat (j+1))

lemma Valid.rho (h : s.Valid) : 0 < s.ρ := lt_of_lt_of_le (by norm_num) h.rate.1

end Score
end

/-!
## From a calibration beat to a rhythm

Compare windows of actual chambers, shifted in steps of length
(base period) P. P contains k calibration beats. A performance
might take longer strides, i.e. multiples of P, as its fundamental
echo length.
-/

namespace Tempo

open SmoothBranching.Geometry

/-- Shift a beat when inspecting a window. -/
def start (dt : ℝ) (j : ℕ) := -(j * dt)

/-- All beats of a base-period window have accent. -/
def InTime (m : Motif) (k : ℕ) (δ : ℝ) (a : Ticker) : Prop :=
  ∀ j ∈ Iio k, Accent m δ a (start m.dt j) (start m.dt (j+1))

/-- Inputs at base station. -/
structure Meter (m : Motif) (a : Ticker) (H : Sheet) : Prop where
  listen : Core.Listen m.target m.tune m.d m.b m.dt a.g H
  sheet : a.toRadGraph = H.extGraph
  front : H.Front a.g

class API : Prop where
  stable {m a H} (k : ℕ) (h : Meter m a H)
    {ι : Type} {l : Filter ι} {f : ι → Ticker} (hf : a.RegularLimit l f) :
    ∃ δ > 0, ∀ᶠ i in l, InTime m k δ (f i)
  accent {m : Motif} {a : Ticker}
    {k : ℕ} (hk : 0 < k) {P : ℝ} (hp : P = k * m.dt)
    {δ : ℝ} (hw : ∀ j : ℕ, ∃ f, a.Window (start P j) f ∧ InTime m k δ f) (i : ℕ) :
    Accent m δ a (start m.dt i) (start m.dt (i+1))

end Tempo

/-! ## Using the chamber-I engine -/

open SmoothBranching.Emitter SmoothBranching.World

/-- Separate conditions on chamber size and emitters. -/
structure Daylight (ρ : ℝ) (c : Core) : Prop where
  fast : 2 < 4 * ρ / c.decay
  beacon : ∃ b : Beacon, b.Valuable c ρ
  range : RangeBound c ρ
  steep : Steep c

namespace Beacon

def profile (c : Core) : Emitter.Profile := ⟨disk, c.T, c.x, c.decay⟩

structure Setup (ρ : ℝ) (c : Core) : Prop where
  pos : 0 < ρ
  market : Market ρ c
  reg : ∀ p ∈ iCoords, ContDiffAt ℝ 2 c.gi p ∧ ∀ᶠ q in 𝓝 p, Sliced (c.gi q)
  spec : Core.Emit.Spec ρ (profile c) c.gi

end Beacon

class DaylightAPI : Prop where
  daylight {ρ c} : Beacon.Setup ρ c → Daylight ρ c

/-!
## Composing a payoff

The common score, including asymptotic fields, determines a cue
for all performances. No continuity of this choice is needed.
-/

/-- Vacuum on the strict pre side. -/
def PreVacuum (c : Core) : Prop :=
  ∀ p : V 4, p 0 < 0 → rad (sp p) ∈ Ioo rim stop → c.h.gap p < 0 →
    Coord.ricci c.ge p = c.lam • c.ge p

class Composer : Prop where
  compose (s : Score) (h : ∃ Ω, s.target.GivesLaw Ω ∧ s.target.Geometry Ω) :
    ∃ q : Cue, ∀ c, s.Plays c → PreVacuum c → Daylight s.ρ c →
      q.Ready c ∧ ∀ S, (q.promise S).Prize s.tune.j s.tune.L⁻¹
  view {s : Score} {c} : s.Match c → ∃ g r, EView s.ρ c g r

end
end

end OAI.MathematicalPhysics.VacuumCollapse.BlackHoleFormation.Law
