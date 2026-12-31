module

public import OAI.MathematicalPhysics.VacuumCollapse.SmoothBranching.ADS.Screen.Kiosk.CollarStation
public import OAI.MathematicalPhysics.VacuumCollapse.SmoothBranching.ADS.Screen.Pilot.Worthy
public import OAI.MathematicalPhysics.VacuumCollapse.SmoothBranching.ADS.Screen.Optic

/-!
# Controls and calibration

A panel identifies the stationary pilot, the design of the measurements,
and optionally a marking system. Measurements at each time have to be put in
a common frame (clock time and axial angle). The zeroth modes chosen by
calibration are essential: the resulting integrated reading is invariant
under infinitesimal clock and axial changes, so it can serve as a control
potential.

* `record` is that reading against a test signal, with `Tone` the width
  requirement on the test.
* `Cal` is a working criterion to validate and linearize these operations.
  It includes conditions for a simple root of the calibration equations.
* `impulse` is a load realizing the metric-and-knob gradient of `record`,
  in inner work units. It respects all gauge compatibility conditions.
* `patch` is an auxiliary load constructor for the force problem; conversely
  to respecting compatibility it **repairs** a given defect.
-/

namespace OAI.MathematicalPhysics.VacuumCollapse.SmoothBranching.ADS.Screen.Kiosk

set_option autoImplicit false
set_option genSizeOf false
set_option genInjectivity false

@[expose] public section
noncomputable section

open ZoomCalc Kin
open scoped Matrix

variable [Request] [Design] [Block]

structure Panel where
  q : Pilot
  reader : Reader
  marks : Option Marks

/-- Period in inner units. -/
abbrev cycle : K := K.pi / ftn

def dialL (a : Dials) (T : K) : K := (a T).2.1
def dialV (a : Dials) (T : K) : K := (a T).2.2

/-! ## Calibration -/

def ave (f : K → K) : K :=
  cycle⁻¹ * ∫ᶻ T in 0..cycle, f T

def slit (f : K → K) (T : K) : K :=
  let F := fun t => ∫ᶻ u in 0..t, f u
  F T - ave F

def tempo (a : Dials) (T : K) : K :=
  dialL a T / ave (dialL a)

/-- Proper clock normalized to period, in outer units, up to choice of origin. -/
def clock (a : Dials) (T : K) : K :=
  ftn * (T + slit (tempo a - 1) T)

/-- Angle in which the axial connection per proper time is constant,
up to choice of origin. -/
def angle (a : Dials) : K → K :=
  slit (dialV a - ave (dialV a) • tempo a)

/-- Integrated reading at origins δ. The observation frame is unrotated by
the marked angle, and we sample at the marked time. -/
def rpt (N : Panel) (c : Pair) (δ : KV 2) (κ : Signal) : K :=
  ftn * ∫ᶻ T in 0..cycle, tempo c.2 T *
    Spectrum.dot (Spectrum.observe (turntable (-angle c.2 T - δ 1))
      (auspice N.q.width N.reader c T)) (κ (clock c.2 T + δ 0))

/-- Calibration residual. -/
def upd (N : Panel) (c : Pair) (M : Marks) (x : KV 2) : KV 2 :=
  M.inv *ᵥ ((fun i => rpt N c (M.step x) (M.ticks i)) - M.target)

def origin (N : Panel) (c : Pair) (M : Marks) : KV 2 :=
  M.step (Classical.epsilon fun x => Price 0 x ∧ upd N c M x = 0)

def record (N : Panel) (c : Pair) (κ : Signal) : K :=
  match N.marks with
  | none => 0
  | some M => rpt N c (origin N c M) κ

def dRecord (N : Panel) (c : Pair) (κ : Signal) (h : Pair) : K :=
  difZ (fun z : K => record N (c + z • h) κ) 0 1

/-! ## Calibration criterion and width -/

structure Tone (N : Panel) (κ : Signal) : Prop where
  lifts : Lifts κ
  per : PerK K.pi κ
  off : N.marks = none → κ = 0
  on (M) (h : N.marks = some M) (t) :
    Hol κ {y | High (-1) ((y-t) / M.radius)}

def SigCost (v : ℝ) (κ : Signal) : Prop := ∀ t, Price v (κ t)

/-- Extra width for tests, to propagate a temporal width query at T. -/
def SigScan (N : Panel) (κ : Signal) (T : K) (q : ℝ) : Prop :=
  Hol κ (disc (life + q) (ftn*T)) ∧
    ∀ M, N.marks = some M → ∀ i, Hol (M.ticks i) (disc (life + q) (ftn*T))

abbrev markerCost : ℝ := c 120

structure Tested (N : Panel) (M : Marks) : Prop where
  reader : N.reader.Ok
  inv_cost : Price (-markerCost) M.inv
  time_pos : 0 < M.radius
  time_cost : Price (-markerCost) M.radius⁻¹
  time_small : Price 5 M.radius
  ang_pos : 0 < M.ang
  ang_cost : Price (-markerCost) M.ang⁻¹
  ang_small : Price 5 M.ang
  tone (i) : Tone N (M.ticks i)
  tick_cost (i) : SigCost (-markerCost) (M.ticks i)

structure NearPilot (p : Pilot) (c : Pair) : Prop where
  cost : Cost 0 c
  bulk : CostF 1 (c.1 - p.g)
  lapse (T) : Price 1 (dialL c.2 T - 1)
  sync (T) : Price (life/2) (dialL c.2 T - dialL c.2 0)
  rate (T) : Price life (dialV c.2 T)

structure Calibrating (N : Panel) (M : Marks) (c : Pair) : Prop where
  tested : Tested N M
  close : NearPilot N.q c
  zero : Price 1 (upd N c M 0)
  jac (x y) (hx : Price 0 x) (hy : Price 0 y) :
    Price 1 (difZ (upd N c M) x y - y)

def Cal (N : Panel) (c : Pair) : Prop :=
  ∀ M, N.marks = some M → Calibrating N M c

/-! ## Control loads and compatibility corrections -/

abbrev Defect := KV 4 → KV 4

class Feedback where
  pulseLoad : Panel → Pair → Signal → Pair
  patch : Panel → Pair → Defect → Pair

variable [Feedback]

def impulse (N : Panel) (c : Pair) (κ : Signal) : Pair :=
  match N.marks with
  | none => 0
  | some _ => Feedback.pulseLoad N c κ

def dImpulse (N : Panel) (c : Pair) (κ : Signal) (h : Pair) : Pair :=
  vary (fun z => impulse N (c + z • h) κ)

export Feedback (patch)

end
end

end OAI.MathematicalPhysics.VacuumCollapse.SmoothBranching.ADS.Screen.Kiosk
