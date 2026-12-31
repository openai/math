module

public import OAI.MathematicalPhysics.VacuumCollapse.SmoothBranching.Past.LR.API
public import OAI.MathematicalPhysics.VacuumCollapse.SmoothBranching.ManTends
public import Mathlib.Analysis.SpecialFunctions.SmoothTransition

/-!
# Sweeping the leg domain

Real-variable Cauchy problem for propagation along the outgoing leg
(cf. SB ADe, ADS exit comparison).

Assume an *a priori* estimate, giving low-order control of solutions
on truncated domains, including a strict metric condition at a
lateral edge. Then get a solution through the target domain.

The space region expands with time; the outer collar is known. There
can be a lateral edge cutting out an image of early retarded times
(`φ ≤ 0`); we can also take the whole ball. All solutions have margins.

Coordinates are the shifted core coordinates of the dispersive estimate
(`t` increasing to the future for this problem); metric components
are physical.
-/

namespace OAI.MathematicalPhysics.VacuumCollapse.SmoothBranching.ADS.Trek.WP

set_option autoImplicit false
set_option genSizeOf false
set_option genInjectivity false

@[expose] public section
noncomputable section

open Past Set Filter
open Past.LR (t)
open scoped ContDiff Matrix Topology Matrix.Norms.Elementwise
open scoped FastInstances FastInstances.Elementwise

abbrev Rep := V 4 → Mat 4 4

def u (p : V 4) : ℝ := t p - rad (sp p)

/-- Positive future-time orientation of a covector.
Used for the edges: negative squared norm and consistent with `dt`.
Require slicing separately. -/
def Forward (G : Mat 4 4) (d : V 4) : Prop :=
  bil G⁻¹ d d < 0 ∧ bil G⁻¹ (Pi.single 0 1) d < 0

/-- Small neighborhood of Minkowski. -/
def safe : ℝ := Classical.epsilon (fun a =>
  0 < a ∧ ∀ G : Mat 4 4, G.IsSymm → ‖G - eta 4‖ ≤ 2 * a → Sliced G)

/-- Domain and parameters.
* `a`, `b`: clocks at start and target slices.
* `e`: background, also exterior solution at low `u`.
* `w`: marker inside this known collar; our exterior agreement
  will use propagation through `w ≤ 0`. -/
structure Track where
  a : ℝ
  b : ℝ
  δ : ℝ
  Λ : ℝ
  φ : V 4 → ℝ
  w : V 4 → ℝ
  e : Rep

def Vacuum (Λ : ℝ) (g : Rep) (p : V 4) : Prop :=
  ∀ᶠ q in 𝓝 p, Coord.ricci g q = Λ • g q

namespace Track
variable (s : Track)

/-- Working interval, including margins for local existence. -/
def interval := Ioo (9 * s.a / 10) (11 * s.b / 10)
def early := Ioo (9 * s.a / 10) (5 * s.a / 4)

/-- Initial solution supplied on this set. -/
def start : Set (V 4) :=
  {p | t p ∈ s.early ∧ 1 ≤ u p ∧ s.φ p ≤ 2 * s.δ}

/-- Truncated domain with top `T` and phase allowance `c`. -/
def past (T c : ℝ) : Set (V 4) :=
  {p | LR.region s.a T p ∧ s.φ p ≤ c}

/-- Fade the initial gauge difference to zero. -/
def fade (p : V 4) : ℝ :=
  Real.smoothTransition (12 - 10 * (t p / s.a))

/-- Domain hypotheses. We ask for the inputs to a hundred orders
above the desired regularity. -/
structure Good (k : ℕ∞ω) : Prop where
  high : 40 ≤ k
  top : k ≤ ∞
  late : 100 ≤ s.a
  later : 2 * s.a ≤ s.b
  margin : s.δ ∈ Ioc 0 1
  phase (p : V 4) (hp : t p ∈ s.interval) :
    ContDiffAt ℝ ∞ s.φ p ∧
      (s.φ p ∈ Icc 0 s.δ → 0 ≤ pd 0 s.φ p) ∧ (u p ≤ 4 → s.φ p = -4)
  marker (p : V 4) (hp : t p ∈ s.interval) :
    ContinuousAt s.w p ∧ (u p ≤ 2 → s.w p < 0) ∧ (3 ≤ u p → 0 < s.w p)
  marker_edge (p : V 4) (hp : t p ∈ s.interval) (hw : s.w p = 0) :
    DifferentiableAt ℝ s.w p ∧ Forward (s.e p) (grad s.w p)
  background (p : V 4) (hp : t p ∈ s.interval) (hu : 0 < u p) :
    ContDiffAt ℝ (k + 100) s.e p ∧ Sliced (s.e p) ∧ ‖s.e p - eta 4‖ ≤ safe
  exterior (p : V 4) (hp : t p ∈ s.interval) (hu : u p ∈ Ioc 0 4) :
    Vacuum s.Λ s.e p

/-- Initial solution. -/
structure Initial (k : ℕ∞ω) (f : Rep) : Prop where
  regular : ∀ p ∈ s.start,
    ContDiffAt ℝ (k + 100) f p ∧ Sliced (f p) ∧ ‖f p - eta 4‖ ≤ safe
  solution : ∀ p ∈ s.start, Vacuum s.Λ f p
  collar : ∀ p ∈ s.start, u p ≤ 3 → f =ᶠ[𝓝 p] s.e
  outflow : ∀ p ∈ s.start, -1 ≤ s.φ p → Forward (f p) (grad s.φ p)

/-- The solution problem, either on a truncation or with `T=b`, `c=0`.
Solution hypotheses include a forward outflow condition in the last
part of the sector. -/
structure Solves (k : ℕ∞ω) (f g : Rep) (T c : ℝ) : Prop where
  regular : ∀ p ∈ s.past T c, ∀ᶠ q in 𝓝 p, ContDiffAt ℝ k g q ∧ Sliced (g q)
  solution : ∀ p ∈ s.past T c, Vacuum s.Λ g p
  gauge : ∀ p ∈ s.past T c, ∀ᶠ q in 𝓝 p,
    LR.H g q - LR.H s.e q = s.fade q • (LR.H f q - LR.H s.e q)
  collar : ∀ p ∈ s.past T c, u p ≤ 2 → g =ᶠ[𝓝 p] s.e
  bottom : ∀ p ∈ s.past T c, t p = s.a → g =ᶠ[𝓝 p] f
  outflow : ∀ p ∈ s.past T c, -1 ≤ s.φ p → Forward (g p) (grad s.φ p)

/-- A priori hypothesis. Truncated solutions enjoy uniform low-order
bounds and strict outflow, including a buffer on the phase range. -/
def Control (k : ℕ∞ω) (f : Rep) : Prop :=
  ∃ ε : ℝ, 0 < ε ∧
    ∀ T ∈ Icc s.a s.b, ∀ c ∈ Icc 0 s.δ, ∀ g : Rep, s.Solves k f g T c →
      ∀ p ∈ s.past T c, ‖g p - eta 4‖ ≤ safe ∧ ‖grad g p‖ ≤ 1 ∧
        (-2 ≤ s.φ p →
          bil (g p)⁻¹ (grad s.φ p) (grad s.φ p) ≤ -ε ∧
          bil (g p)⁻¹ (Pi.single 0 1) (grad s.φ p) ≤ -ε)
end Track

class API : Prop where
  safe_pos : 0 < safe
  safe_sliced (G : Mat 4 4) (hs : G.IsSymm) (h : ‖G - eta 4‖ ≤ 2 * safe) : Sliced G

  solve {s : Track} {k : ℕ∞ω} {f : Rep} :
    s.Good k → s.Initial k f → s.Control k f →
    ∃ g : Rep, s.Solves k f g s.b 0

  /-- The smooth family version, just for propagation on full balls.
  Continuous dependence is needed only in the interior time range. -/
  family {I : Type} [TopologicalSpace I] {s : Track} {A : Set I} {f : I → Rep}
    (hs : s.Good ∞) (hfull : ∀ p : V 4, s.φ p = -4)
    (hf : ∀ i ∈ A, s.Initial ∞ (f i) ∧ s.Control ∞ (f i))
    (ht : ∀ i ∈ A, TendsCOn ∞ (𝓝[A] i) f (f i) s.start) :
    ∃ g : I → Rep, ∀ i ∈ A, s.Solves ∞ (f i) (g i) s.b 0 ∧
      ∀ p ∈ s.past s.b 0, t p ∈ Ioo s.a s.b → TendsCAt ∞ (𝓝[A] i) g (g i) p

end
end

end OAI.MathematicalPhysics.VacuumCollapse.SmoothBranching.ADS.Trek.WP
