module

public import OAI.Analysis.Langlands.IsSignal.SignalBasic
public import OAI.NumberTheory.Langlands.TimeGroup.Measure
public import OAI.NumberTheory.Langlands.BetaDefs
public import OAI.NumberTheory.Langlands.ExplicitArchDefs

/-!
# Correlation costs and jump formulas

Definitions used to express consequences of the wave construction for real signals.
-/

@[expose] public section

noncomputable section

open Set MeasureTheory
open scoped ENNReal

namespace OAI.NumberTheory.Langlands.ArithmeticIntersections

open Analysis.Langlands

open TimeGroup

/-- The universal cutoff constant, for `T > 0`. -/
def jumpCoeff (T : ℝ) : ℝ :=
  (digammaℝ (1/2)).re + (archMeasure (1/2)).real (Ioi T) -
    (primeMeasure univ).real (Ioc 0 T)

/-- Closed time window at zero. -/
def window (G : Type*) (T : ℝ) : Set (TimeGroup G) :=
  {z | |z.1.toAdd| ≤ T}

variable {G : Type*}

/-- Bound on time diameter of the support. -/
def SpanLE (F : TimeGroup G → ℝ) (T : ℝ) : Prop :=
  ∀ x ∈ Function.support F, ∀ y ∈ Function.support F, |x.1.toAdd - y.1.toAdd| ≤ T

variable [Group G] [TopologicalSpace G] [MeasurableSpace G]
  [IsTopologicalGroup G] [CompactSpace G] [BorelSpace G]

/-- Correlation as in P1 wave:cost. -/
def corr (F H : TimeGroup G → ℝ) (z : TimeGroup G) : ℝ :=
  ∫ x, F x * H (x * z) ∂kappa G

/-- Pole term of a signal. -/
def poleCost (F : TimeGroup G → ℝ) : ℝ :=
  (∫ z, F z * Real.exp (-z.1.toAdd / 2) ∂kappa G) *
  ∫ z, F z * Real.exp (z.1.toAdd / 2) ∂kappa G

/-- Jump increment along `z`. -/
def jump (F : TimeGroup G → ℝ) (z : TimeGroup G) : ℝ :=
  ∫ x, (F (x * z) - F x) ^ 2 ∂kappa G

/-- Jump formula constituting the energy (`T` may be the exact time diameter
as long as it is positive). -/
structure HasJumpFormula (E : (TimeGroup G → ℝ) → ℝ≥0∞) (Ω : Measure (TimeGroup G)) : Prop where
  finite_iff {T : ℝ} {F} : 0 < T → IsSignal F →
    (E F ≠ ∞ ↔ IntegrableOn (jump F) (window G T) Ω)
  eq {T : ℝ} {F} : 0 < T → IsSignal F → SpanLE F T → E F ≠ ∞ →
    (E F).toReal = poleCost F + jumpCoeff T * (∫ x, F x ^ 2 ∂kappa G) +
      (∫ z in window G T, jump F z ∂Ω) / 4

/-- Polarization identity at a disjoint pair. -/
def DisjointCost (E : (TimeGroup G → ℝ) → ℝ≥0∞) (Ω : Measure (TimeGroup G))
    (F H : TimeGroup G → ℝ) : Prop :=
  E (F + H) ≠ ∞ ∧ Integrable (corr F H) Ω ∧
    (E (F + H)).toReal - poleCost (F + H) =
      ((E F).toReal - poleCost F) + ((E H).toReal - poleCost H) -
        ∫ z, corr F H z ∂Ω

end OAI.NumberTheory.Langlands.ArithmeticIntersections
