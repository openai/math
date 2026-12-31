module

public import OAI.MathematicalPhysics.NewtonianGravity.Two.PortDefs
public import Mathlib.Analysis.Calculus.ContDiff.Defs
public import Mathlib.Analysis.SpecialFunctions.Pow.Real

@[expose] public section
noncomputable section

open Filter
open scoped ContDiff Real Topology

namespace OAI.MathematicalPhysics.NewtonianGravity.Two

open Symp

/-- A zero of finite odd order. We give the local factorization with a smooth unit. -/
def OddZero (f : ℝ → ℝ) (x : ℝ) : Prop :=
  ∃ d : ℕ, Odd d ∧ ∃ g : ℝ → ℝ, g x ≠ 0 ∧
    ∀ᶠ t in 𝓝 x, ContDiffAt ℝ ∞ g t ∧ f t = (t - x)^d * g t

variable {d : ℕ}

/-- Dilation of center only. -/
def portScale (α : ℝ) (z : Port d) : Port d := (α • z.1, z.2)

/-- The scaled-port form. -/
def scaledPortForm (d : ℕ) (α : ℝ) : Bil (Port d) :=
  prodForm (α^2 • centerForm d) (canon ℝ)

/-- A crossed passage.

`F (x,b,c) = (y,φ,ψ)` gives final center `y` and inlet and outlet momenta `φ,ψ` for
initial center `x`, initial binding `b` and final binding `c`. -/
abbrev Cross (d : ℕ) := Port d → Port d

namespace Cross

variable (F : Cross d)

/-- Inlet point `(x,b,φ)`. -/
def src (z : Port d) : Port d := (z.1, z.2.1, (F z).2.1)

/-- Outlet point `(y,c,ψ)`. -/
def dst (z : Port d) : Port d := ((F z).1, z.2.2, (F z).2.2)

/-- Symplecticity on the crossed graph. -/
structure SympAt (α : ℝ) (z : Port d) : Prop where
  diff : DifferentiableAt ℝ F z
  form : ∀ u v, scaledPortForm d α (fderiv ℝ F.dst z u) (fderiv ℝ F.dst z v)
    = scaledPortForm d α (fderiv ℝ F.src z u) (fderiv ℝ F.src z v)

/-- Transmission: partial derivative of inlet momentum in final binding. -/
def transit (z : Port d) : ℝ := (fderiv ℝ F z (0,0,1)).2.1

/-- Derivative of the center map at fixed bindings, as a block of the full derivative. -/
def block (z : Port d) : Center d →L[ℝ] Center d :=
  (ContinuousLinearMap.fst ℝ ..).comp ((fderiv ℝ F z).comp (ContinuousLinearMap.inl ℝ ..))

theorem block_apply (z : Port d) (u : Center d) :
    F.block z u = (fderiv ℝ F z (u,0)).1 := rfl

/-- Passage conjugated by the dilation of center by `α`. The result uses the larger
center coordinates if `α > 1`. -/
def rescale (α : ℝ) : Cross d :=
  fun z => portScale α (F (portScale α⁻¹ z))

end Cross

namespace Wind

/-!
### The wind and its nominal binding

The parameter `p` encodes two positive constants, the first the binary action at zero
binding (parabolic escape). `phase p b` is the positive phase advance at binding `b > 0`.

The equation `phase p b + Δ = 2π n`, with `Δ` the required momentum increment,
has an explicit solution. To avoid regularity issues at zero we use **two** real
interpolation parameters `η = (a,r)`: they correspond to `n^(-2/3)` and `n^(-1)`.
This also makes the rounding mesh independent of the mass and energy parameters.
-/

/-- Wind parameters at energy `h < 0` with Kepler constants `k,κ`. -/
def par (k κ h : ℝ) : Pair := (k / √(-2 * h), κ * k^2 / √(-2 * h)^3)

def Pos (p : Pair) : Prop := 0 < p.1 ∧ 0 < p.2

/-- Phase advance at positive binding (wind increments last momentum by its negative). -/
def phase (p : Pair) (b : ℝ) : ℝ :=
  2 * π * p.2 / √(b * (2 * p.1 + b))^3

/-- Rounding mesh (take `n > 0`). -/
def mesh (n : ℕ) : Pair := (((n : ℝ)⁻¹) ^ (2 / 3 : ℝ), (n : ℝ)⁻¹)

def IsMesh (η : Pair) : Prop := ∃ n : ℕ, 0 < n ∧ η = mesh n

def rad (p : Pair) (q : ℝ) : ℝ := (p.2 / (1 - q / (2 * π))) ^ (2 / 3 : ℝ)

/-- Smooth unit in the binding formula. -/
def factor (p : Pair) (a q : ℝ) : ℝ :=
  rad p q / (√(p.1^2 + a * rad p q) + p.1)

/-- Smooth unit in the formula for the derivative in the momentum gap. -/
def slope (p : Pair) (a q : ℝ) : ℝ :=
  rad p q / (3 * √(p.1^2 + a * rad p q) * (2 * π - q))

/-- Binding for a prescribed momentum gap. -/
def wb (p η : Pair) (Δ : ℝ) : ℝ :=
  η.1 * factor p η.1 (η.2 * Δ)

/-- Open domain of regularity of the binding formula, in the variables
`(p,a,q) = (p, η.1, η.2 * Δ)`. For positive `a` the last condition is automatic. -/
structure Regular (p : Pair) (a q : ℝ) : Prop where
  pos : Pos p
  lt : q < 2 * π
  radius : 0 < p.1^2 + a * rad p q

end Wind

namespace Cross

variable (F G : Cross d)

/-- Input to the first passage in a join at binding `b`. -/
def left (z : Port d) (b : ℝ) : Port d := (z.1, z.2.1, b)

/-- Input to the second passage in a join at binding `b`. -/
def right (z : Port d) (b : ℝ) : Port d := ((F (left z b)).1, b, z.2.2)

/-- Momentum gap at a join (second inlet minus first outlet). -/
def gap (z : Port d) (b : ℝ) : ℝ :=
  (G (F.right z b)).2.1 - (F (left z b)).2.2

/-- Joined output. The binding `b` is an argument here to allow different ways of
solving the implicit join equation `b = Wind.wb p η (F.gap G z b)`. -/
def product (z : Port d) (b : ℝ) : Port d :=
  ((G (F.right z b)).1, (F (left z b)).2.1, (G (F.right z b)).2.2)

end Cross

end OAI.MathematicalPhysics.NewtonianGravity.Two
