module

public import OAI.MathematicalPhysics.VacuumCollapse.SmoothBranching.ManRadius
public import OAI.MathematicalPhysics.VacuumCollapse.SmoothBranching.ADS.HeadlineBase
public import OAI.MathematicalPhysics.VacuumCollapse.SmoothBranching.ADS.WallPol
public import OAI.MathematicalPhysics.VacuumCollapse.SmoothBranching.CausalDev
public import OAI.MathematicalPhysics.VacuumCollapse.SmoothBranching.Data.LaunchVac
public import OAI.MathematicalPhysics.VacuumCollapse.SmoothBranching.Lor.LorSpaceBasic
public import Mathlib.Analysis.SpecialFunctions.Pow.Real
public import Mathlib.Analysis.SpecialFunctions.Trigonometric.Basic

/-!
# Tangent experiments: finite tests

For "Bulk and both radiation fields", paper ADj and ADl.

* Offsets and sampled wall traces
* Deadline convention ("moving last cut")
* Tangent experiments and tests (a *test* is a compact window of an
  eligible waveform)
* Quantifying at the center
-/

namespace OAI.MathematicalPhysics.VacuumCollapse.SmoothBranching.ADS.Tangent

set_option autoImplicit false

@[expose] public section
noncomputable section

open Set
open scoped Matrix.Norms.Elementwise ContDiff

/-! ## Error conventions

We use strict errors through order k, comparing iterated derivatives in preferred
charts. On cylinder and sphere this simply uses the two stereographic charts (at
each point, using its assigned hemisphere), hence detects the usual smooth convergence
on compacta.

The predicates express jet inequalities, not regularity; regularity comes from the
objects on either side (e.g. wall and seed stresses defined on neighborhoods,
in cylinder frames).
-/

def JetClose {A B : Type}
    [NormedAddCommGroup A] [NormedSpace ℝ A] [NormedAddCommGroup B] [NormedSpace ℝ B]
    (k : ℕ) (ε : ℝ) (f g : A → B) (x : A) : Prop :=
  ∀ j ≤ k, ‖iteratedFDeriv ℝ j f x - iteratedFDeriv ℝ j g x‖ < ε

def TraceClose (k : ℕ) (ε : ℝ) (f g : cyl → Mat 3 3) (q : cyl) : Prop :=
  JetClose k ε (cyl.inChart f (cyl.chart q)) (cyl.inChart g (cyl.chart q)) (cyl.chart q q)

def ClockClose (k : ℕ) (ε : ℝ) (f g : sph 2 → ℝ) : Prop :=
  ∀ θ, JetClose k ε (f ∘ ((sph 2).chart θ).symm) (g ∘ ((sph 2).chart θ).symm)
    ((sph 2).chart θ θ)

/-- Error allowed at precision level k. -/
def tol (k : ℕ) : ℝ := (k + 1 : ℝ)⁻¹

def shiftTol (m : ℝ) (k : ℕ) : ℝ := m ^ (1 - tol k)

/-! ## Clocks and stress -/

/-- Pair of offsets (centering times). -/
abbrev Offset := Pol → sph 2 → ℝ

/-- At each scale a common offset O is used for all seeds, to synchronize clocks.
Each experiment then uses an individual offset o. -/
structure Fits (r : Scale) (O o : Offset) (k : ℕ) : Prop where
  ref (p) : Cd (sph 2) line ∞ (O p)
  smooth (p) : Cd (sph 2) line ∞ (o p)
  sync (p) : ClockClose k (shiftTol r.m k) (o p) (O p)
  timing (p) : ClockClose k (tol k) (o p) (fun _ => r.T + p.sign * (Real.pi / 2))

/-- Sampling stamps on the wall. For p = past the news uses reversed time orientation. -/
def stamp (m : ℝ) (p : Pol) (t : sph 2 → ℝ) (q : cyl) : cyl :=
  (t q.2 + p.sign * m * q.1, q.2)

/-- ⅔ times news u-derivative in cylinder frames (purely angular).
Input news uses extrinsic tensor slots at the unit sphere and is expressed
as a function on a neighborhood in (u,x), x ∈ ℝ³. -/
def radiation (N : V 4 → Mat 3 3) (q : cyl) : Mat 3 3 :=
  (2 / 3 : ℝ) • pull (pd 0 N (cylMap q)) (jac cyl (flat 3) (fun z => z.2.1) q)

/-- Pointwise stress-news test at q.

Feed wall stress τ in the cylinder marking, and signal ⅔ times news u-derivative
(purely angular). Both expressed in ordinary cylinder frames; slots compared at the
same angle and identified simply by time translation (note preferred charts independent
of time). Compare these tensors as functions of (u,angle) through order k. In particular
we use sampling, *not* tensor pullback by the stamp map. -/
def Pulse (U : Set cyl) (τ : cyl → Mat 3 3) (m : ℝ) (p : Pol) (t : sph 2 → ℝ)
    (signal : cyl → Mat 3 3) (k : ℕ) (ε : ℝ) (q : cyl) : Prop :=
  stamp m p t q ∈ U ∧ TraceClose k ε (m • (τ ∘ stamp m p t)) signal q

/-- Moving last cut in calibrated coordinates, given the actual deadline in marked time. -/
def moving (m : ℝ) (t last : sph 2 → ℝ) (θ : sph 2) : ℝ :=
  (last θ - t θ) / m

/-- Last cut and stress-news comparison up to that cut. Supply stress through
the deadline; d is the final cut of the seed, in static calibration; the signal
is given through d with some room. k controls precision (test from u = -k) and
K is the fixed regularity request. To ensure use within the validity domain B
of the extended signal we ask the tested points to lie in B. -/
structure Through (U : Set cyl) (τ : cyl → Mat 3 3) (m : ℝ)
    (t last d : sph 2 → ℝ) (B : Set cyl) (signal : cyl → Mat 3 3) (K k : ℕ) : Prop where
  deadline : ClockClose K (tol k) (moving m t last) d
  pulse : ∀ q : cyl, -(k : ℝ) ≤ q.1 → q.1 ≤ moving m t last q.2 →
    q ∈ B ∧ Pulse U τ m .future t signal K (tol k) q

/-! ## Regular experiments

Stress-news claims for smooth fields and windows; on the two sides we use one
and the same insertion and offsets. In singular requests these comparisons are
*also* made (in addition to `Through`).
-/

structure Waveform where
  pol : Pol
  dom : Set cyl
  signal : cyl → Mat 3 3

structure Experiment where
  data : Data
  waves : Set Waveform

structure Experiment.Valid (E : Experiment) : Prop where
  vac : E.data.SmoothVac
  isOpen : ∀ w ∈ E.waves, IsOpen w.dom
  smooth : ∀ w ∈ E.waves, ∀ q ∈ w.dom, cyl.TensorAt ∞ w.signal q

structure Experiment.Test (E : Experiment) where
  w : Waveform
  mem : w ∈ E.waves
  K : Set cyl
  compact : IsCompact K
  subset : K ⊆ w.dom

def Experiment.Test.Pass {E : Experiment} (a : E.Test) (U : Set cyl)
    (τ : cyl → Mat 3 3) (m : ℝ) (o : Offset) (k : ℕ) : Prop :=
  ∀ q ∈ a.K, Pulse U τ m a.w.pol (o a.w.pol) a.w.signal k (tol k) q

/-! ## Center

The central slice is a second Cauchy slice of a development of reflecting
initial data. We retain a parametrization on the compact sets needed for
comparison with the AF seed.
-/

structure Center (X : Universe) where
  radius : ℝ
  σ : V 3 → X.M

namespace Center

variable {X : Universe} (C : Center X)

def ball : Set (V 3) := {x | rad x ≤ C.radius}

def slice : Set X.M := C.σ '' C.ball

structure Good : Prop where
  pos : 0 < C.radius
  cauchy : X.h.Cauchy X.U C.slice
  cdNear : CdNear (flat 3) X.M ∞ C.σ C.ball
  injOn : InjOn C.σ C.ball
  spacelike : ∀ x ∈ C.ball, (X.h.first (flat 3) C.σ x).PosDef
  face : ∀ x ∈ C.ball, (C.σ x ∈ X.face ↔ rad x = C.radius)

structure Valid (k : ℕ) (T : ℝ) : Prop extends C.Good where
  large : k < C.radius
  timing : ∀ y ∈ C.slice, y ∈ X.face → |(X.mark y).1 - T| < tol k

def data (m : ℝ) : Data := (X.g.scale ((m ^ 2)⁻¹)).data C.σ

/-- Center test: validity and geometric data comparison on growing compacta. -/
structure Hit (r : Scale) (d : Data) (k : ℕ) : Prop extends C.Valid k r.T where
  close : ∀ x, rad x ≤ k → JetClose k (tol k) (C.data r.m) d x

end Center

end
end

end OAI.MathematicalPhysics.VacuumCollapse.SmoothBranching.ADS.Tangent
