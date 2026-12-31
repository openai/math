module

public import OAI.MathematicalPhysics.NewtonianGravity.Two.Outcomes

@[expose] public section
noncomputable section

namespace OAI.MathematicalPhysics.NewtonianGravity.Two.F

open Pair Filter
open scoped ContDiff Topology

/-- Data for the finite normal form. The scalar functions depend on the relative spin
parameter `u` near one; `X` is the moving planar chart, and `E` the normal frame. -/
structure Ellipse where
  leg : ℝ → Cross 3
  X : ℝ → Pair → Pair
  E : ℝ → Pair → End
  θ : ℝ → ℝ
  φ : ℝ → ℝ
  a : ℝ → ℝ
  b : ℝ → ℝ

namespace Ellipse

variable (d : Ellipse)

/-- Generator commuting with rotations. -/
def gen (u : ℝ) : End := d.a u • (1 : End) + d.b u • J

/-- Squared Euclidean radius. -/
def rad (v : Pair) : ℝ := area v (J v)

/-- Planar map at zero outer bindings. -/
def plane (u : ℝ) (x : Pair) : Pair := (d.leg u ((x,0),0)).1.1

/-- Normal transport. -/
def normal (u : ℝ) (x : Pair) : End :=
  (FrmLin.restrict ((d.leg u).block ((x,0),0))).2

/-- Defect in the quadratic normal form. -/
def normalError (u : ℝ) (v : Pair) : End :=
  d.normal u (d.X u v) * d.E u v -
    d.E u (rot (d.θ u) v) * (rot (d.φ u) * (1 + rad v • d.gen u))

structure Valid : Prop where
  chart : ∀ᶠ z in 𝓝 (1, 0), ContDiffAt ℝ ∞ (fun p => d.X p.1 p.2) z
  frame : ∀ᶠ z in 𝓝 (1, 0), ContDiffAt ℝ ∞ (fun p => d.E p.1 p.2) z
  detX : (fderiv ℝ (d.X 1) 0).det = 1
  detE : (d.E 1 0).det = 1
  angle : ∀ᶠ u in 𝓝 1, ContDiffAt ℝ ∞ d.θ u
  phase : ∀ᶠ u in 𝓝 1, ContDiffAt ℝ ∞ d.φ u
  coef : ∀ᶠ u in 𝓝 1, ContDiffAt ℝ ∞ d.gen u
  spin : deriv d.θ 1 ≠ 0
  twist : d.b 1 ≠ 0
  planar : ∀ᶠ u in 𝓝 1, ∀ y : Pair,
    (fun t : ℝ => d.plane u (d.X u (t • y)) - d.X u (rot (d.θ u) (t • y)))
      =o[𝓝 0] (fun t => t^2)
  normal : ∀ᶠ u in 𝓝 1, ∀ y : Pair,
    (fun t : ℝ => d.normalError u (t • y)) =o[𝓝 0] (fun t => t^2)

end Ellipse

/-- The passage uses centers scaled by the reference spin; the steering ball
radius is tested in physical units. -/
def Twisted (T : Setup) : Prop :=
  ∃ d : Ellipse, d.Valid ∧
    T.Scaled d.leg (𝓝 (1, (d.X 1 0, 0), 0)) ∧
    ‖T.σ • d.X 1 0‖ < T.r

/-- Obtain the finite normal form from the dial and density input. -/
def Twist.Spec : Prop :=
  ∀ {S : Station} {σs : ℕ → ℝ}, S.Good → SmallSpin σs → Density.TwistInput S σs →
    ∀ᶠ R in atTop, ∀ᶠ n in atTop, Twisted (S.setup (σs n) R)

end OAI.MathematicalPhysics.NewtonianGravity.Two.F
