module

public import OAI.MathematicalPhysics.VacuumCollapse.SmoothBranching.Hb.Readings
public import OAI.MathematicalPhysics.VacuumCollapse.SmoothBranching.Hb.CellData
public import OAI.MathematicalPhysics.VacuumCollapse.SmoothBranching.Frame.Defs
public import OAI.MathematicalPhysics.VacuumCollapse.SmoothBranching.Spin.Screen

/-!
# Realizations of an optical program

We define how a `Readout` (providing the cells, visible address branches
and phases) and the knobs give all the data of a `Sample`. This
determines the meaning of calibration at a `Program`, requiring zeros of
the readings. The phases in a readout are only used as germs at events.

We don't pin readouts to particular recipes for constructing cells
or solving for visible addresses. Thus intrinsic results on calibrated
programs can support rank arguments with different choices.

`IsMarked` is the main predicate for parabolic stations, working in
combination with geometric hypotheses and sufficient regularity, e.g.
on a periodic working region containing the marked rays. It doesn't yet
capture success of spin, a separate open condition. At top tier it includes
the rate requirements (one of the row types) and pinching requirements on the
bridges.

See Hb6, Hc3, Hc7.

-/

@[expose] public section

namespace OAI.MathematicalPhysics.VacuumCollapse.SmoothBranching.Hb

set_option autoImplicit false

noncomputable section

open Filter Set Matrix Code
open scoped Topology

open scoped ContDiff Matrix.Norms.Elementwise
open Bichar hiding Phase

set_option genSizeOf false
set_option genInjectivity false

/-! ## Tetrad and screen rules

At writes we adapt to the red ray; at logic we need unrestricted
oriented tetrads up to (and with) positive scale. We use the same
construction for both, with a ray and screen pair (here for the
metric `g`, not `physical g`).
-/

def rawFrame (z : Knob → ℝ) (a : Gate) : Mat 4 4 :=
  Matrix.of fun i k => z (.frame a i k)

def rawInit (z : Knob → ℝ) : Fin 3 → V 4 :=
  fun k i => z (.init i k)

section
variable (g : Met) (z : Knob → ℝ) (e : Bichar.Phase)

/-- Event of a gate. -/
def gateAt (a : Gate) : V 4 :=
  if a.kind = .write then Frame.point g e (z (.gateTime a))
  else logicEvent z a

def eventAt : Cord → V 4
  | .arm a => gateAt g z e a.gate
  | .link l => linkEvent z l

def seedScreen : Spin.Pair :=
  let t := z .initTime
  let A := rawInit z
  Spin.init (g (Frame.point g e t)) (ray g 0 e t).2 (A 0) (A 1) (A 2)

/-- Common marking by parallel transport of a single screen frame
along the source ray. -/
def redScreen (t : ℝ) : Spin.Pair :=
  Spin.moved g (z .initTime) (ray g 0 e (z .initTime)) t (seedScreen g z e)

def gateScale (a : Gate) : ℝ :=
  Spin.size (g (gateAt g z e a)) ((rawFrame z a).col 0)

def gateFrame (a : Gate) : Mat 4 4 :=
  let t := z (.gateTime a)
  let G := g (gateAt g z e a)
  let A := rawFrame z a
  if a.kind = .write then Spin.frame G (ray g 0 e t).2 (A.col 0) (redScreen g z e t)
  else Spin.repair G A

end

def redOptical (j : Job) (g : Met) (e : Bichar.Phase) : V 4 → ℝ :=
  Frame.optical g (Frame.read j.a j.P g e) (Frame.readSlots j.a j.P g e Frame.unitNorms)

/-- Gate-event normalization of the red optical phase. Only used at top tier. -/
def writePhase (j : Job) (g : Met) (z : Knob → ℝ) (e : Bichar.Phase)
    (a : Gate) (x : V 4) : ℝ :=
  let v := redOptical j g e
  v x / (grad v (gateAt g z e a) ⬝ᵥ (rawFrame z a).col 0)

structure FramesOK (j : Job) (g : Met) (z : Knob → ℝ) (e : Bichar.Phase) : Prop where
  seed :
    let t := z .initTime
    let G := g (Frame.point g e t)
    let A := rawInit z
    (Cone.ofSlice G).time (A 0) ∧ Spin.InitOK G (ray g 0 e t).2 (A 0) (A 1) (A 2)
  logic : ∀ a ∈ j.c.emitters,
    Spin.RepairOK (g (gateAt g z e a)) (rawFrame z a)
  write : ∀ a ∈ j.c.writes,
    (Cone.ofSlice (g (gateAt g z e a))).time ((rawFrame z a).col 0)

/-! ## A readout and its sample -/

/-- Scaled phase at a given speed and offset. `v` is the
unscaled, zero-offset reading. -/
def withClock (p : ℝ) (z : Knob → ℝ) (n : Node) (s : End) (v : ℝ) :=
  z (.speed n) * (v + p * z (.offset n s))

structure Readout where
  source : Bichar.Phase
  cell : Node → Cell
  address : Socket → Address
  raw : Socket → V 4 → ℝ
  deriving Inhabited

namespace Readout

variable (r : Readout) (j : Job) (g : Met) (z : Knob → ℝ)

def sample : Sample where
  g := g
  z := z
  gate := gateAt g z r.source
  scale := gateScale g z r.source
  frame := gateFrame g z r.source
  U x y := withClock j.P z (x.bridge j.c) x.side (r.raw x y)
  v := writePhase j g z r.source
  rate n := (r.cell n).chart.exponent / j.P

def socketCell (x : Socket) := r.cell (x.bridge j.c)

def direction (x : Socket) : Bichar.Phase :=
  (r.address x).direction (r.socketCell j x) j.P g x.side

/-- Same seam convention across a bridge side. -/
def Coherent : Prop :=
  ∀ x ∈ j.c.sockets, ∀ y ∈ j.c.sockets,
    x.bridge j.c = y.bridge j.c → x.side = y.side →
    (r.address x).i = (r.address y).i

end Readout

/-- Pinching test for bridge bases. -/
def Job.tests (j : Job) (n : Node) : Set (Block × Block) :=
  {b | j.tier = .top → Pinched (j.d.rate n) j.d.gap j.P b}

/-- Strict range of reciprocal slip for using forced clocks. -/
def InRange (z : Knob → ℝ) (u : Node → ℝ) (n : Node) (w : Window) : Prop :=
  0 ≤ u n ∧
  0 < 1 - u n * (z (.offset n .unstable) - z (.offset n .stable)) ∧
  opening z u n < w.bound

namespace Readout

variable (r : Readout) (j : Job) (g : Met) (z : Knob → ℝ)

/-- Readout conditions. No targeting of detuning or rows required.
When `u = 0` the clocks are read for zero detuning. -/
structure Valid (u : Node → ℝ) : Prop where
  red : ∃ rates, Frame.Red j.a j.P g r.source rates
  frames : FramesOK j g z r.source
  margins : (r.sample j g z).Margins j
  cell : ∀ n ∈ j.c.nodes, (r.cell n).Valid j.P g
  range : ∀ n ∈ j.c.nodes, InRange z u n (r.cell n).win
  event : ∀ x ∈ j.c.sockets,
    (r.address x).event (r.socketCell j x) j.P g x.side =
      (r.sample j g z).event x.cord
  reads : ∀ x ∈ j.c.sockets,
    (r.address x).Reads (r.socketCell j x) j.P g x.side
      (opening z u (x.bridge j.c)) (r.raw x)

/-- Calibration equations at parabolic stations. -/
structure Calibrated : Prop extends r.Valid j g z 0 where
  zero : ∀ n ∈ j.c.nodes, (r.cell n).chart.d = 0
  rows : (r.sample j g z).ZeroRows j 0

structure Represents (p : Program) : Prop where
  compatible : Compatible j p z
  source : r.source = p.source
  bridge : ∀ n ∈ j.c.nodes, (r.cell n).dir 0 = p.bridge n
  ray : ∀ x ∈ j.c.sockets, r.direction j g x = p.ray x.cord

end Readout

def Cord.socket : Cord → Socket
  | .arm a => .arm a
  | .link l => .link l .stable

@[simp] theorem Cord.cord_socket (w : Cord) : w.socket.cord = w := by cases w <;> rfl

open Classical in
/-- Update active keys (but not offsets) and rays from a readout. -/
def Readout.update (r : Readout) (j : Job) (g : Met) (z : Knob → ℝ) (p : Program) :
    Program where
  knob k := if k ∈ j.keys ∧ ¬ k.isOffset then z k else p.knob k
  bridge n := if n ∈ j.c.nodes then (r.cell n).dir 0 else p.bridge n
  ray w := if w ∈ j.c.cords then r.direction j g w.socket else p.ray w
  source := r.source

/-- Intrinsic optical realizability. We allow that a pinched basis
can be obtained but isn't that of the realizing cells themselves.

Intended in combination with regularity assumptions on `g`; not
part of this predicate except implicitly in the ray and chart validity
requirements. The high rows use jets, meaningful under sufficient
regularity. -/
structure IsMarked (j : Job) (g : Met) (p : Program) : Prop where
  job : j.Good
  bridge : ∀ n ∈ j.c.nodes, ∃ b ∈ j.tests n, AtBridge j.P g (p.bridge n) b
  realized : ∃ z, ∃ r : Readout, r.Calibrated j g z ∧ r.Represents j g z p

/-! ## Protected rays -/

namespace Program
variable (p : Program)

def half (x : Socket) : Set ℝ := {t | 0 ≤ signed x.side (t - p.time x.cord)}

def point (g : Met) (w : Cord) (t : ℝ) : V 4 :=
  tx t (Bichar.ray g (p.time w) (p.ray w) t).1

def bridgePoint (g : Met) (n : Node) : ℝ → V 4 :=
  Frame.point g (p.bridge n)

end Program

/-- The bridge and source rays, and for each socket the half-ray
from event to bridge. No echo saturation or closure. -/
def protectedRays (c : Circuit) (g : Met) (p : Program) : Set (V 4) :=
  Set.range (Frame.point g p.source) ∪
  (⋃ n ∈ c.nodes, Set.range (p.bridgePoint g n)) ∪
  (⋃ x ∈ c.sockets, (p.point g x.cord) '' (p.half x))

/-- Higher regularity along marked rays. -/
def MarkReg (n : ℕ) (c : Circuit) (g : Met) (p : Program) : Prop :=
  ∀ y ∈ protectedRays c g p, ContDiffAt ℝ n g y

/-- Tail uniformity for convergence arguments about marked programs. -/
def ProgramBundle (j : Job) {ι : Type} (l : Filter ι) (gi : ι → Met)
    (pi : ι → Program) (p : Program) : Prop :=
  ∀ x ∈ j.c.sockets, Bundle j.P x.side l gi
    (fun i => (pi i).time x.cord) (fun i => (pi i).ray x.cord)
    (p.bridge (x.bridge j.c))

/-! ## Spin -/

namespace Readout
variable (r : Readout) (j : Job) (g : Met)

def Spinning : Prop := ∀ n ∈ j.c.nodes, (r.cell n).Spins j.P g

def screen (x : Socket) : Spin.Pair :=
  (r.address x).screen (r.socketCell j x) j.P g x.side

/-- Angle of the screen on the unstable socket in the frame from
the stable, represented as a complex number. Used with slightly
mismatched directions also (then not necessarily unit). -/
def linkSpin (z : Knob → ℝ) (e : Link) : ℂ :=
  Spin.ratio (g (linkEvent z e))
    (r.screen j g (.link e .stable)) (r.screen j g (.link e .unstable))

end Readout

def SpinsSeparated (c : Circuit) (spin : Link → ℂ) : Prop :=
  ∀ e ∈ c.links, ∀ f ∈ c.links, e ≠ f → e.src = f.src → e.dst = f.dst →
    spin e ^ 4 ≠ spin f ^ 4

def SpinOK (j : Job) (g : Met) (p : Program) : Prop :=
  ∃ z, ∃ r : Readout, r.Calibrated j g z ∧ r.Represents j g z p ∧
    r.Coherent j ∧ r.Spinning j g ∧ SpinsSeparated j.c (r.linkSpin j g z)

/-! ## The mark procedure -/

/-- Regularity loss budget from metric to output rows.
The extra zoom term is for using the exact red optical phase at write gates. -/
def Job.loss (j : Job) : ℕ :=
  j.depth + (if j.tier = .top then 4*j.a else 0) + 150

/-- A mark kit is the advice used to read marks for nearby metrics,
including small reciprocal slips, new knob inputs and tilts.
Uses a common depth into the wings at all bridges. -/
structure MarkKit where
  setting : Node → Setting
  seed : Bichar.Phase
  reader : Socket → Reader
  depth : ℕ
  deriving Inhabited

namespace MarkKit

variable (k : MarkKit) (j : Job)

def seam (s : End) : ℤ := match s with
  | .stable => k.depth
  | .unstable => - (k.depth : ℤ)

structure Works (m : ℕ) : Prop where
  job : j.Good
  setting : ∀ n ∈ j.c.nodes, (k.setting n).Works (m + j.depth + 40) j.P
  tests : ∀ n ∈ j.c.nodes, (k.setting n).win.tests = j.tests n
  spun : ∀ n ∈ j.c.nodes, (k.setting n).Spun j.P
  depth : 2 ≤ k.depth
  seam : ∀ x ∈ j.c.sockets, (k.reader x).i = k.seam x.side

/-- Extra property for computational use. -/
def Ready [Skill] : Prop :=
  ∀ n ∈ j.c.nodes, Skill.ready (k.setting n) j.P

/-- Detunings. We include a job argument for uniformity. -/
def detune (_j : Job) (g : Met) (n : Node) : ℝ :=
  ((k.setting n).cell g).chart.d

section
variable (g : Met) (z : Knob → ℝ) (u : Node → ℝ)

def source : Bichar.Phase :=
  Frame.locate j.P g k.seed

def red : Frame.Rates :=
  Frame.read j.a j.P g (k.source j g)

def socketCell (x : Socket) :=
  (k.setting (x.bridge j.c)).cell g

def scan : Readout where
  source := k.source j g
  cell n := (k.setting n).cell g
  address x :=
    (k.reader x).address (k.socketCell j g x) j.P g x.side
      (eventAt g z (k.source j g) x.cord)
  raw x :=
    (k.reader x).phase (k.socketCell j g x) j.P g x.side
      (opening z u (x.bridge j.c))

def sample : Sample :=
  (k.scan j g z u).sample j g z

def eval (tilt : TiltKey → ℝ) : Row → ℝ :=
  (k.sample j g z u).eval j.d tilt

def linkSpin : Link → ℂ :=
  (k.scan j g z u).linkSpin j g z

end

variable (U : Set (V 4)) (g : Met)

/-- Conditions and locality for reading just detunings. -/
structure Bridges : Prop where
  pass : ∀ n ∈ j.c.nodes, (k.setting n).pass g
  keep : ∀ n ∈ j.c.nodes, (k.setting n).keep ⊆ interior U

/-- Local footprint and acceptance guards. Used with `Works`. No
calibration or detuning target conditions. `U` is the working region,
not required echo-invariant. -/
structure Accepts (z : Knob → ℝ) (u : Node → ℝ) : Prop where
  bridges : k.Bridges j U g
  safe : Frame.Safe j.P g k.seed (k.source j g) (interior U)
  reader : ∀ x ∈ j.c.sockets, (k.reader x).Pass (k.socketCell j g x) j.P g x.side
    (eventAt g z (k.source j g) x.cord)
  within : ∀ x ∈ j.c.sockets,
    (k.reader x).within (k.socketCell j g x) j.P g x.side (interior U)
  valid : (k.scan j g z u).Valid j g z u

structure Mounted (z : Knob → ℝ) (p : Program) : Prop where
  accepts : k.Accepts j U g z 0
  calibrated : (k.scan j g z 0).Calibrated j g z
  represents : (k.scan j g z 0).Represents j g z p

end MarkKit

end

end OAI.MathematicalPhysics.VacuumCollapse.SmoothBranching.Hb
