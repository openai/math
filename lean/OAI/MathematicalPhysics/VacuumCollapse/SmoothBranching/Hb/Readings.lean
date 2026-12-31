module

public import OAI.MathematicalPhysics.VacuumCollapse.SmoothBranching.Hb.Program

/-!
# Local formulas for marks

This implements Hb6.1–3 on plain data (`Sample`), before specifying
how the phases and frames were obtained.

* Links. Use a fixed cut time. We read phase values and the full mismatch
  jet (centered at the cut event). We actually add an output for anchoring
  the root, rather than track it by IFT during variation of the metric
  and knobs.
* Gates. Read spacelike jets using the gate's chart. For logic this can
  have arbitrary higher coefficients. Rather than use normal coordinates,
  read metric derivatives directly, with the rows from `metricRows`
  (so all gauge components are also tested).
* Write. Here the chart is affine. Instead of working modulo v² we read
  full residuals, with a polynomial quotient as extra input.

Unless stated otherwise all metric arguments are the periodic representatives.
`physical g` is the physical metric, for the shrinking chamber (`exp (-2t)`).

See also `Program` (active keys). Except data at active keys, values outside
the intended finite indices can be arbitrary. This practice simplifies
reading procedures, in particular through detuning, tilts and repetition.

-/

@[expose] public section

namespace OAI.MathematicalPhysics.VacuumCollapse.SmoothBranching.Hb

set_option autoImplicit false

noncomputable section

open Filter Set Matrix Code
open scoped Topology

open scoped ContDiff Matrix.Norms.Elementwise

def physical (g : Bichar.Met) (y : V 4) : Mat 4 4 :=
  Real.exp (-2 * y 0) • g y

structure Tetrad (G E : Mat 4 4) (b : ℝ) : Prop where
  scale : 0 < b
  pull : SmoothBranching.pull G E = (b ^ 2) • eta 4
  time : 0 < E 0 0
  orient : 0 < E.det

/-! ## Prescriptions -/

def specialConformal (b y : V 4) : V 4 :=
  let Q := bil (eta 4)
  (1 - 2 * Q b y + Q b b * Q y y)⁻¹ • (y - Q y y • b)

def targetPhase (d : Design) (z : Knob → ℝ) (a : Arm) (y : V 4) : ℝ :=
  d.normal a ⬝ᵥ (
    if a.gate.kind = .write then y
    else specialConformal (Pi.single 0 (z (.special a.gate))) y)

/-- Lens prescription. Use only the jet of `d.target` and allow
an additional modification called tilt. -/
def targetLink (d : Design) (tilt : TiltKey → ℝ) (e : Link) : V 3 → ℝ :=
  Taylor.poly (Taylor.through _ d.J) fun m =>
    Taylor.coeff (d.target e) m + tilt (.jet e m)

/-! ## Mark coordinates -/

section
variable (d : Design) (z : Knob → ℝ)

def linkEvent (e : Link) : V 4 :=
  tx (z (.linkTime e)) (fun i => z (.linkPos e i))

def logicEvent (g : Gate) : V 4 :=
  tx (z (.gateTime g)) (fun i => z (.gatePos g i))

def linkCut (e : Link) (x : V 3) : V 4 :=
  linkEvent z e + tx 0 x

/-- Lateral coordinates on the link cut, polynomial in (centered)
spatial coordinates. -/
def linkLat (e : Link) : V 3 → V 2 :=
  Taylor.poly ((Taylor.through _ d.J).filter fun m => 1 ≤ m.card)
    (fun m i => z (.x e i m))

/-- Nonlinear part of the coordinate polynomial at a logic gate. -/
def nonlinear (g : Gate) : V 4 → V 4 :=
  Taylor.poly ((Taylor.through _ (d.J+1)).filter fun m => 2 ≤ m.card)
    (fun m i => z (.chart g i m))

/-- Auxiliary polynomial in the write residual, in gate coordinates. -/
def quotient (g : Gate) : V 4 → ℝ :=
  Taylor.poly (Taylor.through _ (d.J-2)) (fun m => z (.quotient g m))

end

/-! ## Evaluating marks -/

set_option genSizeOf false

/-- Local data for the marks: gate events, scale and tetrad,
optical phases (in spacetime coordinates), normalized write phase,
and rate readings. -/
structure Sample where
  g : Bichar.Met
  z : Knob → ℝ
  gate : Gate → V 4
  scale : Gate → ℝ
  frame : Gate → Mat 4 4
  U : Socket → V 4 → ℝ
  v : Gate → V 4 → ℝ
  rate : Node → ℝ
  deriving Inhabited

namespace Sample

variable (s : Sample) (d : Design)

def event : Cord → V 4
  | .arm a => s.gate a.gate
  | .link e => linkEvent s.z e

def cutPhase (e : Link) (side : End) : V 3 → ℝ :=
  s.U (.link e side) ∘ linkCut s.z e

/-- Link coordinates: stable phase (centered) and lateral coordinates. -/
def linkCoords (e : Link) (x : V 3) : V 3 :=
  tx (s.cutPhase e .stable x - s.cutPhase e .stable 0) (linkLat d s.z e x)

def linkError (e : Link) (target : V 3 → ℝ) (x : V 3) : ℝ :=
  s.cutPhase e .unstable x - s.cutPhase e .stable x - target (s.linkCoords d e x)

/-- Coordinates at gates (`y` in gate coordinates goes to
`s.chart d g y` in spacetime). -/
def chart (g : Gate) (y : V 4) : V 4 :=
  let base := s.gate g + s.frame g *ᵥ y
  if g.kind = .write then base else base + nonlinear d s.z g y

def phase (a : Arm) : V 4 → ℝ :=
  s.U (.arm a) ∘ s.chart d a.gate

def phaseError (a : Arm) (y : V 4) : ℝ :=
  s.phase d a y - targetPhase d s.z a y

/-- Physical metric in gate coordinates, constant scale removed. -/
def metric (g : Gate) (y : V 4) : Mat 4 4 :=
  ((Real.exp (-2 * s.gate g 0)) * s.scale g ^ 2)⁻¹ •
    pull (physical s.g (s.chart d g y)) (jacmat (s.chart d g) y)

/-- Write residual in gate coordinates. -/
def writeError (g : Gate) (y : V 4) : ℝ :=
  let v := s.v g (s.chart d g y)
  let u := fun i => s.phase d (.into ⟨g,i⟩) y
  (∑ i, sign i * u i) - v * u 0 - v ^ 2 * quotient d s.z g y

/-- Reading on a given row, with the target always zero. -/
def eval (tilt : TiltKey → ℝ) : Row → ℝ
  | .rate n => s.rate n - d.rate n
  | .root e => s.cutPhase e .stable 0
  | .link e m => Taylor.coeff (s.linkError d e (targetLink d tilt e)) m
  | .phase a m => Taylor.coeff (fun x => s.phaseError d a (tx 0 x)) m
  | .write g m => Taylor.coeff (s.writeError d g) m
  | .metric g i j m => Taylor.coeff (fun y => s.metric d g y i j) m

def ZeroRows (j : Job) (tilt : TiltKey → ℝ) : Prop :=
  ∀ r ∈ j.rows, s.eval j.d tilt r = 0

end Sample

/-! ## Domains -/

def Job.Good (j : Job) : Prop := 0 < j.P ∧ ∃ Λ, j.d.Good j.c Λ

/-- Open scheduling requirements. -/
structure Ordered (j : Job) (z : Knob → ℝ) : Prop where
  gates : ∀ g ∈ j.c.gates, z (.gateTime g) ∈ Ioo 0 j.P
  ordered : ∀ g ∈ j.c.gates, ∀ g' ∈ j.c.gates, j.d.order g < j.d.order g' →
    z (.gateTime g) < z (.gateTime g')
  links : ∀ e ∈ j.c.links, z (.linkTime e) ∈ Ioo 0 j.P
  unique : InjOn (fun e => z (.linkTime e)) ↑j.c.links
  apart : ∀ g ∈ j.c.gates, ∀ e ∈ j.c.links, z (.gateTime g) ≠ z (.linkTime e)

/-- Strict inequalities for samples, additional to frame and slot conditions. -/
structure Sample.Margins (s : Sample) (j : Job) : Prop where
  speed : ∀ n ∈ j.c.nodes, 0 < s.z (.speed n)
  ordered : Ordered j s.z
  link : ∀ e ∈ j.c.links,
    Function.Bijective (fderiv ℝ (s.linkCoords j.d e) 0)
  fold : j.tier = .top → ∀ g ∈ j.c.writes, s.z (.quotient g 0) ≠ 0

/-- Local conditions on a sample for reading marks. -/
structure Sample.Regular (s : Sample) (j : Job) : Prop where
  metric : ∀ w ∈ j.c.cords, Bichar.Regular s.g (s.event w)
  cd : ∀ w ∈ j.c.cords, ContDiffAt ℝ j.depth s.g (s.event w)
  time : ∀ g ∈ j.c.gates, s.gate g 0 = s.z (.gateTime g)
  logic : ∀ g ∈ j.c.emitters, s.gate g = logicEvent s.z g
  tetrad : ∀ g ∈ j.c.gates, Tetrad (s.g (s.gate g)) (s.frame g) (s.scale g)
  cd_U : ∀ x ∈ j.c.sockets, ContDiffAt ℝ j.depth (s.U x) (s.event x.cord)
  optical : ∀ x ∈ j.c.sockets, ∀ᶠ y in 𝓝 (s.event x.cord), Bichar.Optical s.g (s.U x) y
  red : j.tier = .top → ∀ g ∈ j.c.writes,
    ContDiffAt ℝ j.depth (s.v g) (s.gate g) ∧ s.v g (s.gate g) = 0 ∧
    (s.frame g)ᵀ *ᵥ grad (s.v g) (s.gate g) = Hb.red

/-- Forced opening for slot clocks. The input `u` is the reciprocal
of the desired slip, with zero used in the undetuned case. -/
def opening (z : Knob → ℝ) (u : Node → ℝ) (n : Node) : ℝ :=
  Real.pi * u n / (1 - u n * (z (.offset n .unstable) - z (.offset n .stable)))

@[simp] theorem opening_zero (z : Knob → ℝ) : opening z 0 = 0 := by
  funext
  simp [opening]

end

end OAI.MathematicalPhysics.VacuumCollapse.SmoothBranching.Hb
