module

public import OAI.NumberTheory.Langlands.ArithmeticIntersections.Measurements.Directed.Curvature.Geometry
public import OAI.NumberTheory.Langlands.ArithmeticIntersections.Measurements.Directed.Curvature.Bin
public import Mathlib.Analysis.SpecialFunctions.Trigonometric.Basic

/-! # Quantitative results of curvature -/

@[expose] public section

noncomputable section

namespace OAI.NumberTheory.Langlands.ArithmeticIntersections.Measurements.Directed.Curvature

open Real Filter Tensor
open scoped RealInnerProductSpace

section rat

variable {ι X : Type} [Finite ι]

def ratFormat (d : ι → Type) (x y : ι → X) : Format X ((∀ i, d i) × ∀ i, d i) :=
  (Format.pi fun i => Format.single (x i)).prod (Format.pi fun i => Format.single (y i))

def entropy (d : ι → Type) : ℝ :=
  ∑ᶠ i, log (Nat.card (d i))

variable {d : ι → Type} [∀ i, Finite (d i)] (p : Price X ℚ)
    (g : RatGate d) (x : ℝ → ι → X) (v : ℝ)

def ratCost (x y : ι → X) : ℝ :=
  (p.eval (ratFormat d x y) (fun ab => g ab.2 ab.1)).unbotD 0

/-- Clock bound to obtain in applications. -/
def RatCurve : Prop :=
  ∀ h : ℝ, 0 < h →
    let w := p.width .trivial (sites (x 0) (x h))
    let e := ratCost p g (x 0) (x h) - h * entropy d
    h ≤ w → 0 ≤ e ∧ Bound v w e

/-- Full curvature bounds, including liminf in threshold form. -/
structure Curved : Prop where
  curve : RatCurve p g x v
  lower : ∀ h : ℝ, 0 < h →
    let w := p.width .trivial (sites (x 0) (x h))
    h ≤ w ∧ w * log (cosh (√v / w)) ≤ ratCost p g (x 0) (x h) - h * entropy d
  liminf : ∀ k < v / 2, ∀ᶠ h : ℝ in atTop,
    k < h * (ratCost p g (x 0) (x h) - h * entropy d)

end rat

/-- Deduction of full bounds via vertical equality (one anchor suffices)
and any horizontal bound among these sites (uniform in height). -/
def CurvedTheorem : Prop :=
  ∀ {ι X : Type} [Finite ι] {d : ι → Type} [∀ i, Finite (d i)] {p : Price X ℚ}
    {g : RatGate d} {x : ℝ → ι → X} {v : ℝ},
    p.Law .trivial → (i : ι) →
    (∀ h : ℝ, 0 < h → p.gap .trivial (x 0 i) (x h i) = h) →
    (∀ j, ∃ D, ∀ h : ℝ, p.gap .trivial (x h i) (x h j) ≤ D) →
    RatCurve p g x v → Curved p g x v

/-- The star estimate. -/
def StarTheorem : Prop :=
  ∀ {X E : Type} [NormedAddCommGroup E] [InnerProductSpace ℝ E] [FiniteDimensional ℝ E]
    {p : Price X ℚ} {S : Set E} {site : E → ℝ → X},
    Wedge p S site →
    ∀ x : Bool → E, (∀ i, x i ∈ S) → (∀ i, ‖x i‖ = 1) →
    ∀ θ ∈ Set.Icc 0 π, ⟪x false, x true⟫ = cos θ →
    ∀ v, Curve p starGate (stars site x) v →
      v ≤ 2 * log 2 * (1 - (π - θ - sin θ) / (4 * π))

end OAI.NumberTheory.Langlands.ArithmeticIntersections.Measurements.Directed.Curvature
