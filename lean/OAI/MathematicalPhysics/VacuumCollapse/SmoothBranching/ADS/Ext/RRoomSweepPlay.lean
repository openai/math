module

public import OAI.MathematicalPhysics.VacuumCollapse.SmoothBranching.ADS.Ext.Bus
public import OAI.MathematicalPhysics.VacuumCollapse.SmoothBranching.ADS.Ext.Room.Zones.Face
public import OAI.MathematicalPhysics.VacuumCollapse.SmoothBranching.ADS.Ext.Room.Crew.Theory
public import OAI.MathematicalPhysics.VacuumCollapse.SmoothBranching.ADS.ExteriorEllAxialK
public import OAI.MathematicalPhysics.VacuumCollapse.SmoothBranching.ADS.Ext.RRoomStationDial
public import OAI.MathematicalPhysics.VacuumCollapse.SmoothBranching.ADS.Ext.RSiloWardenHealthy

/-!
# Renewal sweeps

This file gives the procedure and theorem interfaces for the
radial solves in renewal. Compare ADS, § renewal in rattach.

We run a schedule of three solves. These work with metrics, over
the whole compact-profile coordinate space (and with a spectator,
e.g. for slow time), not solution series.

* Wide: respond above, adding certain broad shoulders.
* Upper: respond above, extending to narrower shoulders too.
* Lower: respond below, including additions to the stationary twin.

Here we're taking account of the exposed faces. The face-normal width
might get especially short. The solves use specially oriented slabs;
we get probes and prices through entire zones, not just a short slab
for each ray. A solve uses the radial algorithm and short chamber
theorems of `Room.Radial`; geometry and probes of `Room.Zones`;
calls to effective operators as in `Room.Crew`.

Schedules can run with a single year of wave prescriptions, or
a consecutive pair. The overlap comparison will allow us to check
a fresh single-year test, and next time make a pair replacement,
without transporting ever longer solution procedures between
years. Importantly we can also **render** the single-year tests on
real data; and the comparison can be at a fixed phase only.

* `Act`: real procedure (single year).
* `Schedule`: procedure and data for a run.
* `Schedule.Good`: setup; `Results`: including the output accuracy.
* `Theory`: theorems (including comparison).
-/

namespace OAI.MathematicalPhysics.VacuumCollapse.SmoothBranching.ADS.Ext

set_option autoImplicit false
set_option genSizeOf false
set_option genInjectivity false

@[expose] public section
noncomputable section

open Ultra ZoomCalc

section
variable [Request] [Design] [Forecast]

/-- Sweep solve width. -/
abbrev Year.sweepWidth (y : Year) : ℝ := y.x * c 99.94

/-- Required agreement of solve with seed. -/
abbrev Year.sweepStart (y : Year) : ℝ := y.f * y.menu.v 234.25

variable [Block]

/-- Tiny chamber fee (allows any of the relevant eras). -/
def Year.sweepFee (y : Year) : ℝ := y.x / ((s 801 : ℝ) + y.menu.v 245) ^ 1000

def Menu.sweepTurns (m : Menu) : ℕ := (s 801 + m.v 245) ^ 2000

end

namespace Room.Sweep

open EE.Spot Radial Crew
open Raw (PriceOn)
open Zones hiding Loc radius ray

/-- Threshold at end of wide sweep. -/
def span (pair : Bool) : ℝ := bif pair then 9.5 else 8.8

/-- Solver retreats in both thresholds toward the endpoint. -/
def tick (goal : ℝ) (turns i : ℕ) : Tick :=
  let δ := ((turns : ℝ) - i) / (10 * turns)
  ⟨goal + δ, 0.5 + δ⟩

/-! ## Real solver -/

/-- Setup for masks in one solve. -/
structure Preset where
  stencil : Stencil ℝ
  muffle : ℝ → ℝ → Loc ℝ → ℝ

def Preset.pattern (p : Preset) (i j : Tick) :=
  p.stencil.pattern i j (p.muffle i.a j.a)

section
variable [Request] [Design] [Forecast]

structure Act where
  menu : Menu
  spin : ℝ
  small : ℝ
  sun : MetricSlice ℝ
  tank : MetricSlice ℝ
  a : Preset
  b : Preset
  c : Preset
  A : Seat ℝ
  B : Seat ℝ
  C' : Seat ℝ

namespace Act
variable [Block] (w : Act)

def scene (hi : Bool) (goal : ℝ) (p : Preset) (seat : Seat ℝ) (g : MetricSlice ℝ) :
    SceneData ℝ where
  upper := hi
  turns := w.menu.sweepTurns
  pattern i :=
    let t := tick goal w.menu.sweepTurns
    p.pattern (t i) (t (i + 1))
  background := Kerr.bl w.spin
  seed := g
  residual := seat

def wide : MetricSlice ℝ :=
  printer w.small (w.scene true (span false) w.a w.A w.sun)

def upper : MetricSlice ℝ :=
  printer w.small (w.scene true 8.5 w.b w.B w.wide)

def lower : MetricSlice ℝ :=
  printer w.small (w.scene false 8.5 w.c w.C' w.tank)

end Act
end

/-- Instructions to print single-year sweep tests from stage data. -/
class Broadside [Request] [Design] [Forecast] [Block] where
  score : Stage.Input → Bus → Bus → Act

section
variable [Request] [Design] [Forecast] [Block] [Broadside]

def printWide (p : Stage.Input) (t s : Bus) : MetricSlice ℝ :=
  (Broadside.score p t s).wide

def printUpper (p : Stage.Input) (t s : Bus) : MetricSlice ℝ :=
  (Broadside.score p t s).upper

def printLower (p : Stage.Input) (t s : Bus) : MetricSlice ℝ :=
  (Broadside.score p t s).lower

end

/-! ## Solver data -/

section
variable [Zoom]

structure Part where
  face : Face
  muffle : ℝ → ℝ → Pin → K

def Part.pattern (p : Part) (i j : Tick) :=
  p.face.pattern i j (p.muffle i.a j.a)

variable [Request] [Design] [Forecast]

/-- Solver data including effective operators.

* A: wide; B: upper.
* L: operator for lower input accuracy; C: adding the P family.
* C': sharp-width version on the pocket, with only W and P.
-/
structure Schedule where
  y : Year
  pair : Bool
  ahead : Year
  lam : K
  spin : K
  sun : Sheet
  tank : Sheet
  target : Set Pin
  hi : Set Turn
  lo : Set Turn
  a : Part
  b : Part
  c : Part
  A : Agency
  B : Agency
  L : Agency
  C : Agency
  C' : Agency

namespace Schedule

variable (w : Schedule)

def bg : Sheet := fun x => KerrK.bl w.spin x.2

/-- Wide gets 40 times this price, upper/lower get 20 times it. -/
def credit : ℝ :=
  bif w.pair then 1000 * w.ahead.farPay else w.y.farPay

abbrev endA := span w.pair

variable [Block]

def scheme (goal : ℝ) (p : Part) (o : Agency) (g : Sheet) : Scheme where
  upper := p.face.upper
  turns := w.y.menu.sweepTurns
  pattern i :=
    let t := tick goal w.y.menu.sweepTurns
    p.pattern (t i) (t (i + 1))
  background := w.bg
  seed := g
  residual := o.seat

def wide : Sheet := (w.scheme w.endA w.a w.A w.sun).output

def upper : Sheet := (w.scheme 8.5 w.b w.B w.wide).output

def lower : Sheet := (w.scheme 8.5 w.c w.C' w.tank).output

end Schedule
end

/-! ## Geometry -/

section
variable [Zoom]

/-- Frozen spectator slice of a set. -/
abbrev atSlice (U : Set Pin) (v : K) : Set Point := {x | (v, x) ∈ U}

/-- Probes frozen in the spectator. -/
def fixed (P : Roger) (v : K) : Set (K → Point) :=
  {b | (fun u => (v, b u)) ∈ P}

def shifts (group : Set Turn) : Prop :=
  ∀ h ∈ group, h.O = 1

/-- Wide solves on a zone containing the upper solve. -/
structure Nest (W U : Face) : Prop where
  zone : U.zone 8.6 ⊆ W.zone 8.8
  pocket : U.pocket 8.6 ⊆ W.pocket 8.8
  probes : U.probes 8.6 ⊆ W.probes 8.8
  T : W.frame.T ≤ U.frame.T

/-- Compare s to a receiving zone r. -/
structure Overlap (s r : Face) (a b : ℝ) (v : K) : Prop where
  zone : atSlice (r.zone b) v ⊆ atSlice (s.zone a) v
  pocket : atSlice (r.pocket b) v ⊆ atSlice (s.pocket a) v
  cold : atSlice (r.cold b 0.2) v ⊆ atSlice (s.cold a 0.5) v
  probes : fixed (r.baseProbes b) v ⊆ fixed (s.probes a) v
  T : s.frame.T ≤ r.frame.T

/-- Common cold part for a comparison to the upper solve. -/
def duo (W U : Face) := U.cold 8.5 0.2 ∩ W.cold 8.8 0.2

namespace Part

variable (p : Part)

/-- Extra part of the mask is an invariant zone cutoff. -/
def Masked (group : Set Turn) : Prop :=
  ∀ a ∈ levels, ∀ b ∈ levels, b < a →
    p.face.Muffles a b (p.muffle a b) ∧
      ∀ h ∈ group, ∀ x, p.muffle a b (h.act x) = p.muffle a b x

/-- Configured for printing with this preset. -/
structure Link (v : K) (d : Hy Preset) : Prop extends p.face.Link v d.stencil where
  muffle : ∀ a ∈ levels, ∀ b ∈ levels, b < a →
    ModelsOn (slice (p.muffle a b) v) (d.muffle a b) Set.univ

end Part

variable [Request] [Design] [Forecast] [Block]

/-- Strip geometry through to a common inlet (first-year comparison). -/
def Duel (W U : Face) (y : Year) : Prop :=
  ∃ s : Skein, s.Fits U 8.5 y.sweepFee ∧ s.len ≤ y.sweepWidth ∧
    U.zone 8.5 ⊆ duo W U ∪ s.core ∧ s.core ∩ s.inlet ⊆ duo W U

structure Qualified (F : Face) (y : Year) (target : Set Pin) (group : Set Turn) : Prop
    extends F.OK where
  pays : F.pays y.sweepFee
  width_eq : F.width = y.sweepWidth
  length_le : F.len ≤ y.sweepWidth
  pocket : F.pocket 10 ⊆ target
  horizontal : ∀ x ∈ F.hot 10, ∀ i, |F.normal x i - ray x.2 i| ≤ 1e-18
  score : ∀ h ∈ group, ∀ x, F.score (h.act x) = F.score x
  normal : ∀ h ∈ group, ∀ x ∈ F.hot 10, h.act x ∈ F.hot 10 →
    F.normal (h.act x) = F.normal x

end

/-! ## Costs and regularity -/

section
variable [Zoom]

/-- Low derivative bounds on a pocket in one slice. -/
structure Gentle (F : Face) (a : ℝ) (v : K) (g : MetricSlice K) : Prop where
  pay_d : PriceOn (atSlice (F.pocket a) v) (-F.frame.T) (dm g)
  pay_dd : PriceOn (atSlice (F.pocket a) v) (-(2 * F.frame.T)) (ddm g)

def remote : Set Pin := {x | 0.38 ≤ |radius x.2 - 3|}

/-- Coercivity, also under any higher-price perturbation. -/
def balanced (m : Radial.Mat) : Prop :=
  ∀ n : Radial.Mat, n.IsSymm → High 0 (n - m) → Wholesome 1e-7 n

variable [Request] [Design] [Forecast]

/-- Regularity on a face, including its probes. -/
structure Style (y : Year) (group : Set Turn) (F : Face) (a : ℝ) (g : Sheet) : Prop where
  width : UniformZ y.sweepWidth g
  symm : symmetric g
  coercive : ∀ x, balanced (g x)
  invariant : invariant group g
  probe : On (F.probes a) g
  gentle : ∀ v, Gentle F a v (slice g v)

namespace Schedule
variable (w : Schedule)

/-- Common agency parameters and Ward agreement with a seed. -/
structure Based (o : Agency) (base : Sheet) : Prop where
  year : o.y = w.y
  lam : o.lam = w.lam
  ok : o.OK
  ward : Price w.y.crewRadius (base - o.pivot)

/-- Operator properties to run the radial algorithm. -/
structure Sharp (F : Face) (group : Set Turn) (o : Agency) (base : Sheet) : Prop
    extends w.Based o base where
  strong : o.Strong
  spin : o.Spin group
  free : o.Free (F.pocket 10) w.y.crewCut
  tracks : ∀ a ∈ levels, ∀ g, o.Standing g → UniformZ w.y.sweepWidth g →
    On (F.probes a) g → On (F.probes a) (o.eff g)

/-- A new load falls back to an old one where new waves are asleep. -/
def Sleeps (o old : Agency) (F : Face) : Prop :=
  ∀ a ∈ levels, ∀ t ∈ thresholds, o.Match old (F.cold a t) w.y.crewCut 0

variable [Block]

/-- Conditions for running all three solves. -/
structure Good : Prop where
  years : w.pair = true → w.y.menu.Next w.ahead.menu ∧ w.ahead.x = w.y.f
  spin : |w.spin| ≤ 1 / 2
  hi : shifts w.hi
  lo : shifts w.lo
  dirA : w.a.face.upper = true
  dirB : w.b.face.upper = true
  dirC : w.c.face.upper = false
  geoA : Qualified w.a.face w.y w.target w.hi
  geoB : Qualified w.b.face w.y w.target w.hi
  geoC : Qualified w.c.face w.y w.target w.lo
  maskA : w.a.Masked w.hi
  maskB : w.b.Masked w.hi
  maskC : w.c.Masked w.lo
  nest : Nest w.a.face w.b.face

  sun : Style w.y w.hi w.a.face 10 w.sun
  tank : Style w.y w.lo w.c.face 10 w.tank
  inA : PriceOn (w.a.face.zone 10 ∩ w.target) (50 * w.credit) (vacuum w.lam w.sun)
  inC : PriceOn (w.c.face.zone 10 ∩ w.target) (50 * w.credit) (w.L.eff w.tank)

  A : w.Sharp w.a.face w.hi w.A w.sun
  B : w.Sharp w.b.face w.hi w.B w.sun
  L : w.Based w.L w.tank
  C : w.Based w.C w.tank
  C' : w.Sharp w.c.face w.lo w.C' w.tank

  coldA : w.A.Cheap (w.a.face.cold 10 0.8) w.y.crewCut
  coldB : w.Sleeps w.B w.A w.b.face
  coldC : w.Sleeps w.C w.L w.c.face
  sharpC : w.C.Match w.C' (w.c.face.pocket 10) w.y.crewCut 0

/-- Regularity and accuracy in a zone. The gauge derivative price
is relative to the indicated base (Sun also for the upper solve). -/
structure Output (F : Face) (group : Set Turn) (o : Agency) (a pay : ℝ) (base g : Sheet) :
    Prop extends Style w.y group F a g where
  close : Price w.y.sweepStart (g - base)
  stands : o.Standing g
  fake : Set.EqOn g base remote
  residual : PriceOn (F.zone a ∩ w.target) pay (o.eff g)
  gauge : ∀ v, PriceOn (atSlice (F.pocket a) v) pay (dv (gaugeGap w.bg base g v))

structure Results : Prop where
  wide : w.Output w.a.face w.hi w.A w.endA (40 * w.credit) w.sun w.wide
  upper : w.Output w.b.face w.hi w.B 8.5 (20 * w.credit) w.sun w.upper
  lower : w.Output w.c.face w.lo w.C 8.5 (20 * w.credit) w.tank w.lower

  staysA : Set.EqOn w.wide w.sun (w.a.face.cold w.endA 0.5)
  staysB : Set.EqOn w.upper w.wide (w.b.face.cold 8.5 0.5)
  staysC : Set.EqOn w.lower w.tank (w.c.face.cold 8.5 0.5)

end Schedule
end

/-! ## Rendering -/

section
variable [Zoom] [Request] [Design] [Forecast]
namespace Schedule

variable (w : Schedule)

/-- Credentials to print a single-year test at one phase. -/
structure Prints (v : K) (d : Hy Act) : Prop where
  single : w.pair = false
  menu : Ev (d.menu = w.y.menu)
  small : ∃ κ : K, Reads κ d.small ∧ 0 < κ ∧ High w.y.sweepWidth κ
  spin : Reads w.spin d.spin
  sun : ModelsOn (slice w.sun v) d.sun Set.univ
  tank : ModelsOn (slice w.tank v) d.tank Set.univ
  a : w.a.Link v d.a
  b : w.b.Link v d.b
  c : w.c.Link v d.c
  A : w.A.Seal v d.A (atSlice (w.a.face.hot 10) v)
  B : w.B.Seal v d.B (atSlice (w.b.face.hot 10) v)
  C' : w.C'.Seal v d.C' (atSlice (w.c.face.hot 10) v)

structure Render [Block] (v : K) (d : Hy Act) : Prop where
  wide : ModelsOn (slice w.wide v) d.wide Set.univ
  upper : ModelsOn (slice w.upper v) d.upper Set.univ
  lower : ModelsOn (slice w.lower v) d.lower Set.univ

end Schedule
end

/-! ## Comparison -/

section
variable [Zoom] [Request] [Design] [Forecast]
namespace Schedule

variable (s r : Schedule) (v : K)

/-- Conditions for comparing sweeps. The receiver's year determines
the price; this may be the second year of a pair on the sending
side. Comparison will be done on the **receiving** zones, with
their probes and strips. -/
structure Meets : Prop where
  years : r.y = s.y ∨ (s.pair = true ∧ r.y = s.ahead)
  lam : s.lam = r.lam
  spin : s.spin = r.spin
  sun : slice s.sun v = slice r.sun v
  tank : Price (20 * r.y.farPay) (slice s.tank v - slice r.tank v)
  a : Overlap s.a.face r.a.face s.endA 8.8 v
  b : Overlap s.b.face r.b.face 8.5 8.5 v
  c : Overlap s.c.face r.c.face 8.5 8.5 v
  A : ∃ win > 0,
    s.A.Cross r.A v v (atSlice (r.a.face.zone 8.8) v) (20 * r.y.farPay) win
  B : ∃ win > 0,
    s.B.Cross r.B v v (atSlice (r.b.face.zone 8.5) v) (20 * r.y.farPay) win
  C : ∃ win > 0,
    s.C.Cross r.C v v (atSlice (r.c.face.zone 8.5) v) (20 * r.y.farPay) win

structure Agrees [Block] : Prop where
  wide : PriceOn (atSlice (r.a.face.zone 8.8) v) (16 * r.y.farPay)
    (slice s.wide v - slice r.wide v)
  upper : PriceOn (atSlice (r.b.face.zone 8.5) v) (12 * r.y.farPay)
    (slice s.upper v - slice r.upper v)
  lower : PriceOn (atSlice (r.c.face.zone 8.5) v) (12 * r.y.farPay)
    (slice s.lower v - slice r.lower v)

end Schedule

/-- Data for comparison with an initial solution (e.g. in the first year)
at a fixed phase. For density, the price-improvement property is needed
instead of a specific equation or comparison of operators. -/
structure Lead (y : Year) (F : Face) (seed achieved bg : Sheet) (lam : K)
    (cold : Set Pin) (v : K) (g : MetricSlice K) : Prop where
  width : UniformZ y.sweepWidth g
  wholesome : ∀ x, Wholesome 1e-7 (g x)
  probe : ∀ b ∈ fixed (F.baseProbes 8.5) v, Arc (g ∘ b)
  gentle : Gentle F 8.5 v g
  close : PriceOn (atSlice cold v) (20 * y.farPay) (g - slice seed v)
  gauge : PriceOn (atSlice (F.pocket 8.5) v) (20 * y.farPay)
    (dv (DeT.w g (slice bg v) - DeT.w (slice seed v) (slice bg v)))
  earn : ∃ win > 0, ∀ q,
    PriceOn (atSlice (F.zone 8.5) v) q (g - slice achieved v) →
      PriceOn (atSlice (F.pocket 8.5) v) (min (12 * y.farPay) (q + win))
        (ein lam g - ein lam (slice achieved v))

end

class Theory : Prop where
  balanced_of_close [Zoom] {g g₀ : Radial.Mat} (h : Wholesome 1e-6 g₀)
    (hd : ∀ i j, |g i j - g₀ i j| ≤ 1e-101) :
    balanced g

  results [Zoom] [Request] [Design] [Forecast] [Block] {w : Schedule}
    (hw : w.Good) : w.Results
  render [Zoom] [Request] [Design] [Forecast] [Block] {w : Schedule}
    (hw : w.Good) {v : K} {d : Hy Act} (hp : w.Prints v d) :
    w.Render v d

  agrees [Zoom] [Request] [Design] [Forecast] [Block] {s r : Schedule}
    (hs : s.Good) (hr : r.Good) {v : K} (hm : s.Meets r v) :
    s.Agrees r v

  lead_upper [Zoom] [Request] [Design] [Forecast] [Block] {w : Schedule}
    (hw : w.Good) {v : K} {g : MetricSlice K}
    (hd : Duel w.a.face w.b.face w.y)
    (hp : Lead w.y w.b.face w.sun w.upper w.bg w.lam (duo w.a.face w.b.face) v g) :
    PriceOn (atSlice (w.b.face.zone 8.5) v) (12 * w.y.farPay) (g - slice w.upper v)

  lead_lower [Zoom] [Request] [Design] [Forecast] [Block] {w : Schedule}
    (hw : w.Good) {v : K} {g : MetricSlice K}
    (hp : Lead w.y w.c.face w.tank w.lower w.bg w.lam (w.c.face.cold 8.5 0.2) v g) :
    PriceOn (atSlice (w.c.face.zone 8.5) v) (12 * w.y.farPay) (g - slice w.lower v)

export Sweep.Theory (balanced_of_close results render agrees lead_upper lead_lower)

end Room.Sweep

end
end

end OAI.MathematicalPhysics.VacuumCollapse.SmoothBranching.ADS.Ext
