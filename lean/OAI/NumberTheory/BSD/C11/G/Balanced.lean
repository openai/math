module

public import OAI.NumberTheory.BSD.C11.Tag
public import OAI.NumberTheory.BSD.C11.G.Plane
public import Mathlib.MeasureTheory.Measure.WithDensity

@[expose] public noncomputable section
set_option autoImplicit false
open MeasureTheory Filter
open scoped RealInnerProductSpace

namespace OAI.NumberTheory.BSD.C11.G

def Plane.penalty (β : ℝ) (X : Plane) : ℝ :=
  X 0 0 * X 1 1 - β * X 0 1 ^ 2

def Plane.pair (β : ℝ) (X Y : Plane) : ℝ :=
  X 0 0 * Y 0 0 + X 1 1 * Y 1 1 + 2 * β * X 0 1 * Y 0 1

variable {Ω : Type*} [MeasurableSpace Ω]

/-- Basic size and one-sided square bounds for the two comparison tests. -/
structure Sized (flip : Bool) (ν : Measure Ω) (s : Ω → Plane) : Prop where
  measurable : Measurable s
  integrable : Integrable s ν
  posA : MemLp (fun x => max ⟪Plane.A flip, s x⟫ 0) 2 ν
  negB : MemLp (fun x => max (-⟪Plane.B flip, s x⟫) 0) 2 ν

/-- Zero total degree, square-integrability at one comparison test, and
a charged energy inequality conditional on full square-integrability.
Only the mixed Euler entry `e` is needed (at coordinate tests).
There is no normalization by mass. -/
structure Balanced (flip : Bool) (β e : ℝ) (ν : Measure Ω) (s : Ω → Plane) : Prop where
  mean_zero : ∫ x, s x ∂ν = 0
  memLp_A : MemLp (fun x => ⟪Plane.A flip, s x⟫) 2 ν
  ineq : MemLp s 2 ν → ∀ J : SimpleFunc Ω Plane,
    Plane.b ^ 2 * (e + ∫ x, (Plane.penalty β (s x + J x) - Plane.penalty β (s x)) ∂ν)
      ≤ ∫ x, ⟪Plane.A flip, s x + J x⟫ ^ 2 ∂ν

/-- Right minus left in the integrands of the moment inequality. -/
def slack (β : ℝ) (t : Tag) (v : ℝ) : ℝ :=
  v * Plane.pair β t.g t.T - t.T.det * Plane.penalty β t.g - v ^ 2

structure LawMoment (β c : ℝ) (μ : Measure Ω) (f : Ω → Tag) (v : Ω → ℝ) : Prop where
  memLp : MemLp v 2 μ
  mean : ∫ x, v x ∂μ = c
  second : 0 ≤ ∫ x, slack β (f x) (v x) ∂μ

namespace Shift
variable (flip : Bool) (N : ℕ)

def matrix (T : Plane) : Plane :=
  (Plane.twist flip N).cast ℝ + T

def rank (T : Plane) : ℝ := -(matrix flip N T).det

def score (t : Tag) (v : ℝ) : Plane := t.g - v • (matrix flip N t.T)⁻¹

def weight (μ : Measure Ω) (f : Ω → Tag) : Measure Ω :=
  μ.withDensity (fun x => ENNReal.ofReal (rank flip N (f x).T))

end Shift

class MomentStep : Prop where
  reduce {Ω : Type} [MeasurableSpace Ω] {β c : ℝ}
      {μ : Measure Ω} [IsProbabilityMeasure μ] {f : Ω → Tag} {v : Ω → ℝ}
      (hl : TagLaw c μ f) (hm : Measurable v) (hi : Integrable v μ) (hn : ∀ᵐ x ∂μ, 0 ≤ v x)
      (h : ∀ flip, ∀ᶠ N in atTop,
        let R := fun x => Shift.rank flip N (f x).T
        let ν := Shift.weight flip N μ f
        let s := fun x => Shift.score flip N (f x) (v x)
        (∀ᵐ x ∂μ, 0 < R x) →
        (∫ x, R x ∂μ) = N^2 →
        ν Set.univ = N^2 →
        Sized flip ν s →
        Balanced flip β ((N:ℝ)^2 * ∫ x, Plane.penalty β (f x).g ∂μ) ν s) :
      LawMoment β c μ f v

end OAI.NumberTheory.BSD.C11.G
