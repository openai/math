module

public import OAI.NumberTheory.Langlands.ArithmeticIntersections.Measurements.Directed.Curvature.Gate
public import OAI.NumberTheory.Langlands.ArithmeticIntersections.Measurements.Directed.Curvature.Bound
public import OAI.NumberTheory.Langlands.Tensor.Law
public import Mathlib.Analysis.InnerProductSpace.Basic
public import Mathlib.LinearAlgebra.FiniteDimensional.Defs

/-!
# Recovery from curvature: statement

A price on a Euclidean cone times time-axis. We assume a Euclidean upper bound on gap,
equality vertically, and the exchange curvature lower bound.
The recovery theorem gives that the placement is isometric. With the additional star
curvature lower bound on two unit rays, it gives that the rays are opposite.
-/

@[expose] public section
noncomputable section

namespace OAI.NumberTheory.Langlands.ArithmeticIntersections.Measurements.Directed.Curvature

open Tensor (Format)

variable {X E ι : Type} [Finite ι]

/-- Input and output sites read, respectively, input bits and output bits. -/
def format (g : Gate ι) (x y : ι → X) : Format X (ι → Bool) :=
  ((Format.pi fun i => Format.single (x i)).prod
    (Format.pi fun i => Format.single (y i))).pull
      ⟨fun a => (a, g a), fun _ _ h => congrArg Prod.fst h⟩

open Classical in
def sites (x y : ι → X) : Finset X :=
  (Set.finite_range x).toFinset ∪ (Set.finite_range y).toFinset

variable (p : Tensor.Price X ℚ)

def cost (g : Gate ι) (x y : ι → X) : ℝ :=
  (p.eval (format g x y) (fun _ => 1)).unbotD 0

/-- Curvature lower bound for placements, with vertical width lower bound as a premise. -/
def Curve (g : Gate ι) (x : ℝ → ι → X) (variance : ℝ) : Prop :=
  ∀ h : ℝ, 0 < h →
    let w := p.width .trivial (sites (x 0) (x h))
    h ≤ w → Bound variance w (cost p g (x 0) (x h) - h * (Nat.card ι * Real.log 2))

/-- Trivial-tariff gap at sites. -/
def d (site : E → ℝ → X) (x y : E) (t u : ℝ) : ℝ :=
  p.gap .trivial (site x t) (site y u)

variable [NormedAddCommGroup E] [InnerProductSpace ℝ E]

/-- Star gate placement. -/
def stars (site : E → ℝ → X) (x : Bool → E) (t : ℝ) (i : Option Bool) : X :=
  site (i.elim 0 x) t

/-- Data needed on the cone of charges. -/
structure Wedge (S : Set E) (site : E → ℝ → X) : Prop where
  zero_mem : 0 ∈ S
  add_mem : ∀ {x y}, x ∈ S → y ∈ S → x + y ∈ S
  smul_mem : ∀ {a : ℝ} {x}, 0 ≤ a → x ∈ S → a • x ∈ S
  law : p.Law .trivial
  vertical : ∀ x ∈ S, ∀ t u, d p site x x t u = |t - u|
  upper : ∀ x ∈ S, ∀ y ∈ S, ∀ t u,
    d p site x y t u ≤ √(‖x - y‖ ^ 2 + (t - u) ^ 2)
  exchange : ∀ x : Bool → E, (∀ i, x i ∈ S) →
    Curve p swap (fun t i => site (x i) t)
      (2 * Real.log 2 * ‖x true - x false‖ ^ 2)

/-- Recovered isometry and antipodality. -/
structure Recovered (S : Set E) (site : E → ℝ → X) : Prop where
  exact_gap : ∀ x ∈ S, ∀ y ∈ S, ∀ t u,
    d p site x y t u = √(‖x - y‖ ^ 2 + (t - u) ^ 2)
  antipodal : ∀ x : Bool → E, (∀ i, x i ∈ S) → (∀ i, ‖x i‖ = 1) →
    Curve p starGate (stars site x) (2 * Real.log 2) → x false + x true = 0

def RecoveryTheorem : Prop :=
  ∀ {X E : Type} [NormedAddCommGroup E] [InnerProductSpace ℝ E] [FiniteDimensional ℝ E]
    {p : Tensor.Price X ℚ} {S : Set E} {site : E → ℝ → X},
    Wedge p S site → Recovered p S site

end OAI.NumberTheory.Langlands.ArithmeticIntersections.Measurements.Directed.Curvature
