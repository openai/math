module

public import OAI.MathematicalPhysics.VacuumCollapse.StableAttractors.Ep.ThirdRibbonTubeBid
public import OAI.MathematicalPhysics.VacuumCollapse.StableAttractors.CalcLocalInv
public import OAI.MathematicalPhysics.VacuumCollapse.StableAttractors.Ribbon.SolverApprox

/-!
# Internal formulas for planner

ELens.1–5. Algorithm in this file.

For one bend, given host and bid:

* Set up chart and entrance data, aligning to design frame.
* Given small tuners (`State`), set up guide ODE
  (tangent turns with the shutter). Make this the guide of
  a tube with annular incoming.
* Tune for high precision in the guide geodesic equation
  and calibration jets, in the low metric of the inner solve.
  Both tuners are functions of shutter coordinate; iterate
  simultaneously.
* Take final design with accessories.

All formulas are of course globally defined. Interpretations here
for valid inputs and appropriate domains.
-/

namespace OAI.MathematicalPhysics.VacuumCollapse.StableAttractors.Ep.DraftPlan

set_option autoImplicit false

public section
noncomputable section

@[expose] section
open Ribbon
open Ray (Phase)

/-- In the aiming chart: fix transverse tail label y, varying
longitudinal tail label, transverse momentum ratio and ray clock. -/
def dial (y : X 2) (x : X 4) : ℝ × Phase 3 :=
  (x 3, X.cons (x 0) y, -X.cons 1 (xx x))

/-- Coordinate of label (longitudinal momentum normalized), clock zero. -/
def corner (w : Phase 3) := ixt (w.1 0) (-X.tail w.2) 0

/-- Matrix by columns (first, transverse pair, last). -/
def panel (k : X 4) (e : Mat 4 2) (j : X 4) : Mat 4 := Mat.tp (ixt k e.tp j)

variable [Epoch]

/-- Normalized and actual entrance parameters. -/
def origin : ℝ := -7.5

def entryU : ℋ ℝ := origin * shutter

/-- All data of planner in centered clocks. -/
structure Context where
  /-- Lens price; determines waist and other scales. -/
  h : ℝ
  /-- Cutoff for the interior build. -/
  hi : ℝ
  /-- Builder switch. -/
  mast : ℝ
  /-- Nominal launch. -/
  key : Phase 3
  /-- Host in centered clock. -/
  L : Loom
  b : Bid

namespace Context
variable [Cur] (C : Context)

def span := ribbonSpan C.h
def launch := Rig.runway C.span C.mast C.L

/-! ## Local aiming system -/

def label (x : X 4) : Phase 3 :=
  (dial C.b.2.1 x).2

/-- Aiming chart into centered master. -/
def endpoint (x : X 4) :=
  C.launch.E (x 3) (C.label x)

/-! With independent variable `x` in aiming coordinates:
`g` the physical metric (centered master), `G` its value at
`endpoint x`, `J` the Jacobian of `endpoint`. -/

def g := C.launch.g
def G (x : X 4) := C.g (C.endpoint x)
def J := jac C.endpoint

/-- Affine null velocity in master, dual to minus the first aiming differential. -/
def null (x : X 4) := Rig.null C.launch (x 3) (C.label x)

/-- Screen in master from tube builder, before null lifts. -/
def raw (x : X 4) := Rig.spindle C.launch (x 3) (C.label x)

/-- Master to aiming coordinates; use key for inverse branch. -/
def solve := localInv C.endpoint (corner C.key)

/-! ## Frame setup

Guide phase: position `x` (aiming), intended affine velocity `k`
(master). Use the first aiming coordinate as time parameter instead
of affine time; `pitch` is the frequency of that coordinate (rate of
change in affine time). Thus tangent is `k` divided by pitch.
Choose null lifts for the screen to make it perpendicular to this
velocity. -/

def pitch (x k : X 4) := - (C.G x).bil (C.null x) k

/-- Tangent in master. -/
def tangent (x k : X 4) := (C.pitch x k)⁻¹ • k

/-- Tangent in aiming coordinates. -/
def track (x k : X 4) := (C.J x).inv.mv (C.tangent x k)

def lift (x k : X 4) : X 2 :=
  fun i => (C.G x).bil (C.tangent x k) ((C.raw x).tp i)

def screen (x k : X 4) := Rig.screen C.launch (x 3) (C.label x) (C.lift x k)

/-! Incident pose and design frame from the bid.
Start at the entrance event with incident velocity `k0`;
`a0` frequency there; `w` dipole knob. -/

def inc := C.b.1.1
def frame := C.b.1.2.1
def roll := C.b.1.2.2.1
def entrance := Ray.event 0 C.inc
def start := C.solve C.entrance

def k0 := Ray.vel (C.G C.start) 0 C.inc.2
def a0 := C.pitch C.start C.k0
def w := (2 / C.a0) • C.roll

/-- Coordinates on screen. -/
def color (g : Mat 4) (e : Mat 4 2) (v : X 4) : X 2 :=
  fun i => g.bil (e.tp i) v

/-- Entrance screen columns in master, before orientation. -/
def chairs := C.screen C.start C.k0

/-- Project design columns to the screen and read coordinates. -/
def palette : Mat 2 :=
  Mat.tp fun i => color (C.G C.start) C.chairs (C.frame.tp (tx i))

def gram := (Mat.one 2).pull C.palette

/-- Orthonormalize via Cholesky. -/
def O := C.palette.mm C.gram.chol.inv

/-- Use the same orientation matrix at other positions and velocities. -/
def orient (x k : X 4) := (C.screen x k).mm C.O

/-- Adjusted origin for U. -/
def z := C.start 0 - entryU

/-- Aiming coordinates adjusted by a translation; first is `U`. -/
def aim (y : X 4) := C.solve y - ixt C.z 0 0

/-! ## Guided ODE -/

/-- Tuners. Force correction in oriented tube coordinates;
annular coefficients. -/
abbrev State := ℝ → X 4 × (Fin Lens.modes → X 2)

/-- Columns in master: tangent, oriented screen, ruling generator. -/
def send (x k : X 4) :=
  panel (C.tangent x k) (C.orient x k) (C.null x)

/-- Leading transverse term for a given turn parameter rate. -/
def flash (r : ℝ) : X 4 :=
  ixt 0 ((r / 2) • C.w) 0

/-- Leading turn per unit of pitch (in oriented tube coordinates). -/
def veer (u : ℝ) := C.flash (Shutter.W shutter u)

/-- Connection contribution in master. -/
def bend (x k : X 4) := (conn C.g (C.endpoint x) (C.tangent x k)).mv k

/-- RHS for k: prescribe its covariant derivative along the guide,
by force components in the basis of `send` (turned tube basis). -/
def steer (S : State) (u : ℝ) (x k : X 4) :=
  (C.send x k).mv (C.pitch x k • C.veer u - (S u).1) - C.bend x k

/-- Normalized phase. Last three position components (relative
to entrance, in shutter units); velocity k. -/
abbrev Course := X 3 × X 4

def coords (u : ℝ) (y : X 3) :=
  X.cons (C.z + u) (X.tail C.start + shutter • y)

/-- Normalized ODE (time in shutter units). -/
def field (S : State) (t : ℝ) (y : Course) : Course :=
  let u := shutter * t
  let x := C.coords u y.1
  (X.tail (C.track x y.2), shutter • C.steer S u x y.2)

def initial : Course := (0, C.k0)

/-- Trajectory of the normalized ODE. -/
def ride (S : State) (t : ℝ) := Ode.flow (C.field S) origin t C.initial

/-- Guide position (aiming coordinates), parameter u. -/
def posn (S : State) (u : ℝ) :=
  C.coords u (C.ride S (u / shutter)).1

/-- Intended affine velocity (master). -/
def vector (S : State) (u : ℝ) :=
  (C.ride S (u / shutter)).2

/-- Frequency along guide. -/
def freq (S : State) (u : ℝ) :=
  C.pitch (C.posn S u) (C.vector S u)

/-- Master clock acceleration along ruling. -/
def corrected (x : X 4) :=
  let n := C.null x
  (- (conn C.g (C.endpoint x) n).mv n 0)

/-- Seed to realize guide, with tube time affine to second order there. -/
def seed (S : State) : Seed where
  z := C.z
  y := C.b.2.1
  P u := xx (C.posn S u)
  offset u := C.posn S u 3
  a u := C.null (C.posn S u) 0
  b u := C.corrected (C.posn S u)
  lift u := C.lift (C.posn S u) (C.vector S u)

/-- Annulus settings to use with this tube. -/
def ann (S : State) : Ann Lens.modes where
  w := C.w
  c u := (S u).2
  O := C.O

end Context

/-! ## Linear probes

In tube coordinates (oriented), along guide. Linear probes are
`response` and `pulse` (assuming sufficient differentiability). -/

/-- Lowered version of `Lens.accel`, ∇_u(a ∂_u). Linear in the metric. -/
def response (g : X 4 → Mat 4) (a : ℝ → ℝ) (u : ℝ) : X 4 :=
  fun i => a u * Lens.lc g (Lens.ax u) i 0 0 + deriv a u * g (Lens.ax u) i 0

/-- Calibration jets (also linear). -/
def pulse (ℓ : ℝ) (x : X 4) (g : X 4 → Mat 4) (j : ℕ) : X 2 :=
  fun i => ℓ ^ j * pds (List.replicate (j + 1) (tx 0)) (pd (tx i) g) x 0 0

/-! ## Updating both tuners -/

namespace Context
variable [Cur] (C : Context)

def tube (S : State) : Tube :=
  let p := loomParts C.span C.mast C.hi C.L (C.seed S)
  ⟨C.L.ambient, p.1, p.2.1, p.2.2⟩

def incoming (S : State) :=
  (C.ann S).incoming C.span (C.tube S) C.b.2.2

/-- A very deep finite approximation; also used as outer iteration count. -/
def count := Epoch.num 110000100

/-- Trial fields of the inner solve: finite approximation. -/
def envelope (S : State) :=
  approx count C.span (C.tube S) (C.incoming S)

/-- Physical host in tube coordinates turned by `O`. -/
def host (S : State) :=
  (C.tube S).gX C.O

/-- Add to host to obtain "low" metric. -/
def coat (S : State) :=
  (C.tube S).pX C.O (C.envelope S)

/-- Updated force correction.
In host metric the acceleration on guide is frequency times veer,
minus old correction; lowering fixes the veer.
Thus at fixed point of `update` the response in low metric is zero. -/
def error (S : State) (u : ℝ) : X 4 :=
  let a := C.freq S
  (C.host S (Lens.ax u)).inv.mv (response (C.coat S) a u + a u • C.veer u)

/-- Padded harmonic table (see `Lens.harmonic`). -/
def harmonic (j : ℕ) : X 2 :=
  if hj : j < txJ then ((j + 1).factorial : ℝ) • Leg.fromC (star (C.b.1.2.2.2 ⟨j, hj⟩))
  else 0

/-- Calibration targets as in `Lens.goal`. -/
def aimHess (u : ℝ) (j : ℕ) :=
  (2 / C.a0 * Shutter.W shutter u * (waist C.h / aperture C.h) ^ j) • C.harmonic j

/-- Updated annular coefficients. Numerator written using
the remainder from the mean potential lemma;
equivalently, W times old setting minus ℓ times calibration residual
(pulse in low metric minus target).
The cushion `ℓ^0.95` allows division even in the onset. -/
def adjust (S : State) (u : ℝ) (j : Fin Lens.modes) :=
  let ℓ := waist C.h
  let w := Shutter.W shutter u
  let x := Lens.ax u
  let rem := ℓ • pulse ℓ x (C.coat S) j - w • (S u).2 j
  (w + ℓ ^ (0.95 : ℝ))⁻¹ •
    ((ℓ • C.aimHess u j - rem) - ℓ • pulse ℓ x (C.host S) j)

def update (S : State) : State :=
  fun u => (C.error S u, C.adjust S u)

def stepMask (u : ℝ) := Real.smoothTransition (62 - (u / shutter) ^ 2)

/-- The update, localized. -/
def step (S : State) : State :=
  fun u => stepMask u • C.update S u

/-! ## Final guide -/

def last := C.step^[count] 0

def focus (S : State) : Lens.Focus where
  O := C.O
  a := C.freq S
  a0 := C.a0
  aim := C.aim

/-- Recipe and accessories taken at the last iteration. -/
def plan : Planner where
  seed := C.seed C.last
  ann := C.ann C.last
  focus := C.focus C.last

end Context
end

end
end

end OAI.MathematicalPhysics.VacuumCollapse.StableAttractors.Ep.DraftPlan
