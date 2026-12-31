module

public import OAI.MathematicalPhysics.VacuumCollapse.StableAttractors.Cyl.SixthHorizonDefs

/-!
# Paper III, Theorem B: visible ray in a self-similar vacuum geometry

We exhibit the spacetime in a single global chart with temporal coordinate 0.
The similarity horizons and ray are described in auxiliary smooth charts of
this same spacetime. We state the beam result in the form of two-sided bounds
on the *whole* displacement map, thus also controlling both singular values.
-/

@[expose] public section
noncomputable section

namespace OAI.MathematicalPhysics.VacuumCollapse.LightFocusing.Echo

set_option autoImplicit false

open StableAttractors

open Set Filter Topology
open StableAttractors.Cyl

/-- Future timelike arc, regular up to endpoints. -/
def Arc (D : Set (X 4)) (g : GField) (x y : X 4) : Prop :=
  ∃ f : ℝ → X 4, f 0 = x ∧ f 1 = y ∧ ∀ t ∈ Icc (0 : ℝ) 1,
    f t ∈ D ∧ CAt 1 f t ∧ Timelike (g (f t)) dtCov (deriv f t)

def Chronological (D : Set (X 4)) (g : GField) :=
  Relation.TransGen (Arc D g)

/-- Vacuum spacetime with echo of log length `L`, and no nonzero Killing field.
The echo is coordinate dilation by `exp (-L)`: in these coordinates it preserves
the metric components, hence multiplies the metric by `exp (-2*L)`. -/
structure VacuumEcho (k : ℕ) (D : Set (X 4)) (g : GField) (L : ℝ) : Prop where
  open_ : IsOpen D
  connected : IsConnected D
  regular : ∀ x ∈ D, TemporalAt k g x
  vacuum : ∀ x ∈ D, ric g x = 0
  positive : 0 < L
  invariant : ∀ x, Real.exp (-L) • x ∈ D ↔ x ∈ D
  components : ∀ x ∈ D, g (Real.exp (-L) • x) = g x
  no_killing : ∀ V : X 4 → X 4, (∀ x ∈ D, DifferentiableAt ℝ V x ∧ lie V g x = 0) →
    ∀ x ∈ D, V x = 0

/-- A similarity horizon given as a radial graph in coordinates.
`F` maps from these coordinates to the global ones. `h` is a radius function
depending on time and angle. -/
structure Sheet where
  F : X 4 → X 4
  h : Horizon

/-- The sheet as a set in global coordinates. -/
def Sheet.points (A : Sheet) : Set (X 4) :=
  A.F '' {x | gap A.h x = 0}

def Sheet.metric (A : Sheet) (g : GField) :=
  pullMetric A.F g

/-- Smooth coordinates around the sheet. `IsHorizon` specifies a regular null
radial graph with radius in (0.24, 0.26), on the entire cylinder. Coordinate time
is temporal and positively oriented there (so sections are spacelike). We only
need the charts to land in D in a neighborhood of the graphs. `periodic` and
`scales` express the echo invariance of the sheets. -/
structure Similarity (k : ℕ) (D : Set (X 4)) (g : GField) (L : ℝ)
    (s : Side) (A : Sheet) : Prop where
  smooth : ∀ x ∈ tube 1, CAt ⊤ A.F x
  det : ∀ x ∈ tube 1, (jac A.F x).det ≠ 0
  injective : InjOn A.F (tube 1)
  mem : A.points ⊆ D
  temporal : ∀ x, gap A.h x = 0 → Temporal (A.metric g x)
  oriented : ∀ x, gap A.h x = 0 →
    IsTime (A.metric g x) dtCov (jac A.F x 0)
  horizon : IsHorizon k s (A.metric g) univ A.h
  periodic : Cyl.Periodic A.h L
  scales : ∀ x ∈ tube 1, A.F (Cyl.echo s L x) = Real.exp (-L) • A.F x

open StableAttractors.Ray

/-- Null-ray state in a sheet chart, with sheet time as parameter.
Components: spatial position and spatial momentum. -/
abbrev State := ℝ → Phase 3

def place (z : State) (t : ℝ) := event t (z t)

def Sheet.ray (A : Sheet) (z : State) (t : ℝ) := A.F (place z t)

/-- Future-incomplete null generator, described by the ray Hamilton equations
in sheet coordinates. Its tangent for affine parameter `-d` is the raised momentum. -/
structure Generator (D : Set (X 4)) (g : GField) (A : Sheet) (z : State) (d : ℝ → ℝ) :
    Prop where
  sol : Sol (A.metric g) 0 z univ
  on_graph : ∀ t, gap A.h (place z t) = 0
  affine : ∀ t, HasDerivAt d (-clock (A.metric g (place z t)) 0 (z t).2) t
  pos : ∀ t, 0 < d t
  limit : Tendsto d atTop (𝓝 0)
  no_endpoint : ∀ x ∈ D, ¬Tendsto (A.ray z) atTop (𝓝 x)

/-- Infinitesimal beam from the event at time `a`:
displacement at time `t` per variation of spatial initial momentum.
`p` denotes the variation; its class modulo multiples of the original
momentum parametrizes the two-dimensional input screen. -/
def displacement (g : GField) (z : State) (a t : ℝ) (p : X 3) : X 4 :=
  X.cons 0 (fderiv ℝ (flow g 0 a t) (z a) (0, p)).1

/-- Squared length of the displacement in the output screen. The screen vector
is represented in the time slice: varying at fixed affine parameter rather than
fixed coordinate time would just change the displacement by a multiple of the tangent. -/
def sizeSq (g : GField) (z : State) (a t : ℝ) (p : X 3) : ℝ :=
  (g (place z t)).bil (displacement g z a t p) (displacement g z a t p)

/-- Comparison ellipse (squared norm), shrinking at powers q₀ and q₁.
Evaluate on coordinates on the input screen independent of the final time. -/
def ellipse (q : Fin 2 → ℝ) (d : ℝ) (y : X 2) : ℝ :=
  ∑ i, (d ^ (q i) * y i) ^ 2

structure Beam (g : GField) (z : State) (d : ℝ → ℝ) : Prop where
  differentiable : ∀ a t, DifferentiableAt ℝ (flow g 0 a t) (z a)
  no_conjugate : ∀ a t p, a < t →
    (displacement g z a t p = 0 ↔ ∃ r : ℝ, p = r • (z a).2)
  powers : ∃ q : Fin 2 → ℝ, 0 < q 0 ∧ q 0 < q 1 ∧
    ∀ a, ∃ R : X 3 →ₗ[ℝ] X 2,
      (∀ p, R p = 0 ↔ ∃ r : ℝ, p = r • (z a).2) ∧
      ∃ c C : ℝ, 0 < c ∧ 0 < C ∧ ∀ᶠ t in atTop, ∀ p,
        c * ellipse q (d t) (R p) ≤ sizeSq g z a t p ∧
        sizeSq g z a t p ≤ C * ellipse q (d t) (R p)

def Profile (b : ℝ) (g : GField) (γ : ℝ → X 4) (d : ℝ → ℝ) : Prop :=
  ∃ P : ℝ → ℝ, (∃ T > 0, Function.Periodic P T) ∧
    (∃ x, 0 < P x) ∧ (∃ x, P x < 0) ∧
    ∀ t, kretsch g (γ t) = d t ^ (-b) * P (Real.log (d t))

def Visibility (D : Set (X 4)) (g : GField) (γ : ℝ → X 4) (C : Sheet) : Prop :=
  ∀ y ∈ C.points, ∀ M : ℝ,
    (∃ t, M < kretsch g (γ t) ∧ Chronological D g (γ t) y) ∧
    (∃ t, kretsch g (γ t) < -M ∧ Chronological D g (γ t) y)

def ExampleExists (k : ℕ) (b : ℝ) : Prop :=
  ∃ D g L H C z d,
    VacuumEcho k D g L ∧
    Similarity k D g L .inner H ∧ Similarity k D g L .outer C ∧
    Disjoint H.points C.points ∧
    Generator D g H z d ∧ Profile b g (H.ray z) d ∧
    Beam (H.metric g) z d ∧ Visibility D g (H.ray z) C

/-- III, Theorem B. -/
def VisibleRay : Prop :=
  ∀ k : ℕ, 2 ≤ k → ∃ ε : ℝ, 0 < ε ∧ ∀ b ∈ Ioo 2 (2 + ε), ExampleExists k b

end OAI.MathematicalPhysics.VacuumCollapse.LightFocusing.Echo
