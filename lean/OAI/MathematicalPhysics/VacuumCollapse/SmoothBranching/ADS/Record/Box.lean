module

public import OAI.MathematicalPhysics.VacuumCollapse.SmoothBranching.Eikonal.API
public import OAI.MathematicalPhysics.VacuumCollapse.SmoothBranching.Lor.LorPath
public import OAI.MathematicalPhysics.VacuumCollapse.SmoothBranching.ManJNorm
public import OAI.MathematicalPhysics.VacuumCollapse.SmoothBranching.ManSphere

/-!
# Short collar boxes for wall records

We work near the last cut as in ADn2. Here are the coordinates in which we
will do both the hyperbolic and geometric optics constructions. The cut
is on `depth = 0`. The old development occupies the portion `depth ≥ 0`
on the pre side of a graph horizon.

See `Box.Layout` for the basic geometry and `Box.Safe` for the required
shortness/joint robustness conditions.

It is convenient to use a time triangle `K` (no truncation of
pasts except at initial time). The key causal compactification
`links` encloses *all* the causal relations in this triangle for a class
of metric perturbations preserving the pre. Even in this compactified
relation, the past of a horizon point is pre except possibly along the
same ruling. This will allow uniform choices both in the arguments dealing
with BC (ADo3) and in studying regular incidence in the construction
of wall records.
-/

namespace OAI.MathematicalPhysics.VacuumCollapse.SmoothBranching.ADS.Record

set_option autoImplicit false

@[expose] public section
noncomputable section

open Set Filter Topology Bichar
open scoped ContDiff Matrix Matrix.Norms.Elementwise

/-- Collar box parameters. The reference compact metric `g₀`,
graph function (pre: `t < -A`), and horizon generator tag. Values only
matter around a fixed larger collar (for the metric) and in the box (tag).
`eps` is for the metric perturbation test. -/
structure Box where
  T : ℝ
  ell : ℝ
  R : ℝ
  eps : ℝ
  g₀ : Met
  A : V 3 → ℝ
  tag : V 4 → sph 2

/-- Spatial radius. Keep the ball inside a fundamental cube of the unit torus
for the constraint construction. -/
def radius : ℝ := 1/4

def rho (x : V 3) : ℝ := radius^2 - x ⬝ᵥ x

def depth (p : V 4) : ℝ := rho (sp p)

def half : Set (V 4) := {p | 0 ≤ depth p}

def band (R : ℝ) : Set (V 4) := {p | |p 0| < R ∧ |depth p| < R}

def closedBand (R : ℝ) : Set (V 4) := {p | |p 0| ≤ R ∧ |depth p| ≤ R}

namespace Box

variable (B : Box)

def gap (p : V 4) : ℝ := p 0 + B.A (sp p)

def beta (p : V 4) : ℝ := p 0 + B.ell * depth p

def height (p : V 4) : ℝ := |p 0| + B.ell * depth p

def Both (s : ℝ) : Set (V 4) := {p ∈ half | B.height p ≤ s}

/-- Closed triangle. -/
def K : Set (V 4) := {p | 0 ≤ p 0 ∧ 0 ≤ depth p ∧ B.beta p ≤ B.T}

def H : Set (V 4) := {p ∈ B.K | B.gap p = 0}

def Z : ℝ := B.T / B.ell

/-- Both bottom and control-support masks use nonnegative depth and
threshold `m` in the A coordinate. -/
def mask (m : V 3 → ℝ) : Set (V 3) :=
  {x | 0 ≤ rho x ∧ (rho x ≤ B.Z → m x ≤ B.A x)}

structure Mask (σ : ℝ) (m : V 3 → ℝ) : Prop where
  size (x) : |m x| ≤ σ
  lip (x y) : dist (m x) (m y) ≤ σ * dist x y

structure Sized : Prop where
  T_pos : 0 < B.T
  ell_pos : 0 < B.ell
  R_pos : 0 < B.R
  eps_pos : 0 < B.eps
  narrow : 4 * B.R < radius^2
  room : 4 * (B.T + B.Z) < B.R

/-- Basic geometry. In particular each horizon point is causally reached
on the horizon from a foot with the same ruling tag. -/
structure Layout : Prop extends B.Sized where
  graph_cd : ∀ x, |rho x| < B.R → ContDiffAt ℝ 3 B.A x
  graph_ne : ∀ x, |rho x| < B.R → grad B.A x ≠ 0
  cut : ∀ x, rho x = 0 → -B.A x ∈ Icc (B.T / 3) (2 * B.T / 3)
  edge : ∀ p ∈ B.K, B.beta p = B.T → 0 < B.gap p
  cd : ∀ p ∈ band B.R, ContDiffAt ℝ 4 B.g₀ p
  symm : ∀ p ∈ band B.R, (B.g₀ p).IsSymm
  past {x y} : (Lor.ofSlice B.g₀).Causal B.K x y → B.gap y < 0 → B.gap x < 0
  born : ∀ y ∈ B.H, ∃ x ∈ B.H,
    x 0 = 0 ∧ B.tag x = B.tag y ∧ (Lor.ofSlice B.g₀).Causal B.H x y

structure Fits (k : ℕ) (g : Met) : Prop where
  cd : ∀ p ∈ band B.R, ContDiffAt ℝ k g p
  symm : ∀ p ∈ band B.R, (g p).IsSymm
  close : ∀ p ∈ band B.R, jnorm k (g - B.g₀) p ≤ B.eps

structure Agrees (k : ℕ) (g : Met) : Prop extends B.Fits k g where
  eq : ∀ p ∈ B.K, B.gap p ≤ 0 → g p = B.g₀ p

/-- Open tests (relative to symmetry). -/
structure Angles (ell : ℝ) (g : Met) (p : V 4) : Prop where
  sliced : Sliced (g p)
  time : (Lor.ofSlice g).time p (tx 1 0)
  normal : 0 < bil (g p)⁻¹ (grad depth p) (grad depth p)
  plus : (Lor.ofSlice g).TemporalAt (fun q => q 0 + ell * depth q) p
  minus : (Lor.ofSlice g).TemporalAt (fun q => q 0 - ell * depth q) p

/-- Actual past in the triangle. -/
def Past (g : Met) (q : V 4) : Set (V 4) :=
  {p | (Lor.ofSlice g).Causal B.K p q}

/-- Optical function from the initial graph label. -/
def w (g : Met) : V 4 → ℝ :=
  B.A ∘ Eikonal.localFoot g 0 B.A

/-- Characteristic foot map. -/
def foot (g : Met) : V 4 → V 3 :=
  Eikonal.back g (B.w g) 0

structure Front (g : Met) (φ : V 4 → ℝ) : Prop where
  sol : ∀ p ∈ B.K, Eikonal.Solution g φ p
  out : ∀ p ∈ B.K, grad depth p ⬝ᵥ Eikonal.direction g φ p < 0

/-- Ready collar box. We can send in optical fronts not just at the
central direction but also for all nearby directions (aperture).
For later smoothness upgrade we require smooth germ of the latter
slice labels at the target. -/
structure Safe : Prop extends B.Layout where
  angles {g} : B.Fits 3 g → ∀ p ∈ band B.R, Angles B.ell g p
  front {g} : B.Fits 3 g → B.Front g (B.w g)
  bottom {g} : B.Fits 3 g → ∀ x, tx 0 x ∈ B.K → B.w g (tx 0 x) = B.A x
  send {g} : B.Fits 3 g → ∀ q ∈ B.K,
    ∀ᶠ ξ in 𝓝 (grad (B.w g) q), Wav (g q) ξ →
      ∃ φ, B.Front g φ ∧ φ q = 0 ∧ grad φ q = ξ ∧
        ∀ᶠ x in 𝓝 (sp q), ContDiffAt ℝ ∞ (φ ∘ tx (q 0)) x

def links : Set (V 4 × V 4) :=
  closure {p | ∃ g, B.Agrees 4 g ∧ (Lor.ofSlice g).Causal B.K p.1 p.2}

/-- Data as the triangles shrink to a spacelike cut at the wall. -/
structure Collapse (Bs : ℕ → Box) (R ell : ℝ) (G : Met) (A : V 3 → ℝ) : Prop where
  R_pos : 0 < R
  ell_pos : 0 < ell
  layouts : ∀ᶠ n in atTop, (Bs n).Layout ∧ (Bs n).R = R ∧ (Bs n).ell = ell
  short : Tendsto (fun n => (Bs n).T) atTop (𝓝 0)
  eps : Tendsto (fun n => (Bs n).eps) atTop (𝓝 0)
  metric : TendsCOn 3 atTop (fun n => (Bs n).g₀) G (closedBand R)
  angles : ∀ p ∈ closedBand R, Angles ell G p
  graph : ∀ x, rho x = 0 → TendsCAt 3 atTop (fun n => (Bs n).A) A x
  vertical : ∀ x, rho x = 0 → ∃ c : ℝ, 0 < c ∧ grad A x = c • grad rho x

class Optics : Prop where
  safe {Bs R ell G A} : Collapse Bs R ell G A → ∀ᶠ n in atTop, (Bs n).Safe
  link {B : Box} {x y : V 4} : B.Safe → (x, y) ∈ B.links →
    x ∈ B.K ∧ y ∈ B.K ∧
    (B.gap y ≤ 0 →
      B.gap x < 0 ∨ B.gap x = 0 ∧ B.gap y = 0 ∧ B.tag x = B.tag y)

end Box

end
end

end OAI.MathematicalPhysics.VacuumCollapse.SmoothBranching.ADS.Record
