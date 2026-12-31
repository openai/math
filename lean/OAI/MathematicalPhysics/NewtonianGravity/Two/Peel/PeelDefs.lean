module

public import OAI.MathematicalPhysics.NewtonianGravity.Symp.Defs
public import Mathlib.Analysis.Calculus.ContDiff.Defs
public import Mathlib.Analysis.Calculus.Deriv.Basic
public import Mathlib.Analysis.SpecialFunctions.Trigonometric.Basic

@[expose] public section

noncomputable section

open Set Filter
open scoped Topology Real ContDiff

namespace OAI.MathematicalPhysics.NewtonianGravity.Two.Peel

open Symp

/-- One canonical pair. -/
abbrev Pair := ℝ × ℝ

/-- `((θ,L),z)`: absolute action, lifted phase, angular variables. -/
abbrev State (Z : Type) := Pair × Z

/-- Include time and its momentum (minus energy). -/
abbrev Ext (Z : Type) := State Z × Pair

/-- Also include parameters `m` (e.g. masses) and the evolution variable `p`. -/
abbrev Point (M Z : Type) := (M × ℝ) × Ext Z

variable {M Z : Type}

/-! Named projections for points. -/

namespace Point

abbrev m (x : Point M Z) := x.1.1
abbrev p (x : Point M Z) := x.1.2
abbrev θ (x : Point M Z) := x.2.1.1.1
abbrev L (x : Point M Z) := x.2.1.1.2
abbrev z (x : Point M Z) := x.2.1.2
abbrev t (x : Point M Z) := x.2.2.1
abbrev h (x : Point M Z) := x.2.2.2

/-- Set outer radial momentum. -/
def atP (x : Point M Z) (s : ℝ) : Point M Z := ((x.m, s), x.2)

/-- Add to phase and time. -/
def add (x : Point M Z) (a b : ℝ) : Point M Z :=
  (x.1, ((x.θ + a, x.L), x.z), x.t + b, x.h)

/-- Act on angular variables. -/
def mapZ (x : Point M Z) (f : Z → Z) : Point M Z :=
  (x.1, (x.2.1.1, f x.z), x.2.2)

end Point

/-- Kepler constants as functions of external parameters. -/
structure Pole (M : Type) where
  k : M → ℝ
  κ : M → ℝ

namespace Pole
variable (P : Pole M)

/-- Binary energy as a function of the action. -/
def e (m : M) (L : ℝ) : ℝ := -(P.k m)^2 / (2 * L^2)

/-- Its L-derivative. -/
def freq (m : M) (L : ℝ) : ℝ := (P.k m)^2 / L^3

/-- Limiting action given escape speed. `h` denotes minus total energy. -/
def action (m : M) (h w : ℝ) : ℝ := P.k m / √(w^2 + 2*h)

/-- Minus outer energy. -/
def gap (x : Point M Z) : ℝ := P.e x.m x.L + x.h

def D (x : Point M Z) : ℝ := x.p^2 / 2 + P.gap x

/-- The pole term of the Hamiltonian. -/
def pole (x : Point M Z) : ℝ := P.κ x.m / P.D x

/-- Full singular clock advance for one wind. Peeling from `+∞` rather than a fixed positive
cut eliminates the regular term of (Wphase). -/
def span (m : M) (h L : ℝ) : ℝ :=
  2 * π * P.κ m / √(2 * (P.e m L + h))^3

/-- Full singular phase advance for one wind. -/
def angle (m : M) (h L : ℝ) : ℝ := P.freq m L * P.span m h L

def shear (x : Point M Z) : Point M Z :=
  x.add (P.angle x.m x.h x.L) (P.span x.m x.h x.L)

end Pole

variable [NormedAddCommGroup M] [NormedSpace ℝ M]
variable [NormedAddCommGroup Z] [NormedSpace ℝ Z]

def stateForm (ωz : Bil Z) : Bil (State Z) := prodForm (canon ℝ) ωz

def extForm (ωz : Bil Z) : Bil (Ext Z) := prodForm (stateForm ωz) (canon ℝ)

/-- The data held fixed during averaging. `sym` lists any angular linear symmetries that
should be preserved; `conserved` likewise lists angular integrals. -/
structure Problem (M Z : Type)
    [NormedAddCommGroup M] [NormedSpace ℝ M]
    [NormedAddCommGroup Z] [NormedSpace ℝ Z]
    extends Pole M where
  m₀ : M
  k_pos : 0 < k m₀
  κ_pos : 0 < κ m₀
  k_analytic : AnalyticAt ℝ k m₀
  κ_analytic : AnalyticAt ℝ κ m₀
  h₀ : ℝ
  h_pos : 0 < h₀
  ωz : Bil Z
  symplectic : IsSymp ωz
  revZ : Z ≃ₗᵢ[ℝ] Z
  revZ_involutive : Function.Involutive revZ
  revZ_omega (x y) : ωz (revZ x) (revZ y) = -ωz x y
  sym : Set (Z ≃ₗᵢ[ℝ] Z)
  sym_omega : ∀ g ∈ sym, ∀ x y, ωz (g x) (g y) = ωz x y
  conserved : Set (Z → ℝ)
  conserved_analytic : ∀ᶠ z in 𝓝 (0 : Z), ∀ J ∈ conserved, AnalyticAt ℝ J z

variable (P : Problem M Z)

namespace Problem

def L₀ : ℝ := P.action P.m₀ P.h₀ 0

def Ω : Bil (Ext Z) := extForm P.ωz

def rev (x : Point M Z) : Point M Z :=
  ((x.m, -x.p), ((-x.θ, x.L), P.revZ x.z), -x.t, x.h)

/-- Near zero speed and zero angular coordinates (the range where we peel), uniformly in
phase and time. -/
def near : Filter (Point M Z) :=
  Filter.comap (fun x => (x.m, x.p, x.L, x.z, x.h)) (𝓝 (P.m₀, 0, P.L₀, 0, P.h₀))

/-- On the outgoing half, with positive D. -/
def good : Filter (Point M Z) := P.near ⊓ 𝓟 {x | 0 ≤ x.p ∧ 0 < P.D x}

/-- Extended-state Hamiltonian vector field at a point (holding `m,p` fixed). -/
def field (H : Point M Z → ℝ) (x : Point M Z) : Ext Z :=
  ham (fun _ => P.Ω) (fun u => H (x.1, u)) x.2

/-- Pole plus given regular part. -/
def full (R : Point M Z → ℝ) : Point M Z → ℝ := P.pole + R

end Problem

/-- Analyticity, phase periodicity, and time translation invariance. -/
structure AnalyticPeriodic (F : Point M Z → ℝ) : Prop where
  analytic : ∀ᶠ x in P.near, AnalyticAt ℝ F x
  periodic : ∀ᶠ x in P.near, ∀ (n : ℤ) (b : ℝ), F (x.add (2*π*n) b) = F x

/-- Hypotheses on the regular term in (Wnormal). -/
structure Regular (R : Point M Z → ℝ) : Prop extends AnalyticPeriodic P R where
  constant_phase : ∀ᶠ x in P.near, P.D x = 0 → ∀ a, R (x.add a 0) = R x
  rev : ∀ᶠ x in P.near, R (P.rev x) = R x
  sym : ∀ᶠ x in P.near, ∀ g ∈ P.sym, R (x.mapZ g) = R x
  conserved : ∀ᶠ x in P.near, ∀ J ∈ P.conserved,
    fderiv ℝ J x.z (P.field R x).1.2 = 0

/-- After finite analytic averaging. -/
def Averaged (n : ℕ) (R : Point M Z → ℝ) : Prop :=
  ∃ Q S : Point M Z → ℝ, AnalyticPeriodic P Q ∧ AnalyticPeriodic P S ∧
    (∀ᶠ x in P.near, ∀ a, Q (x.add a 0) = Q x) ∧
    ∀ᶠ x in P.near, R x = Q x + P.D x ^ n * S x

/-- Data at infinity for a given speed: `((m,h),(φ,z))`. -/
abbrev EndAux (M Z : Type) := (M × ℝ) × ℝ × Z

def Problem.endBase (φ : ℝ) : EndAux M Z := ((P.m₀, P.h₀), φ, 0)

/-- Label point corresponding to data at infinity (clock component taken zero). -/
def Problem.endPoint (w p : ℝ) (a : EndAux M Z) : Point M Z :=
  ((a.1.1, p), ((a.2.1, P.action a.1.1 a.1.2 w), a.2.2), 0, a.1.2)

end OAI.MathematicalPhysics.NewtonianGravity.Two.Peel
