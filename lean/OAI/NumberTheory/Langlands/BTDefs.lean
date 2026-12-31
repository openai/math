module

public import OAI.NumberTheory.Langlands.RankedBasic
public import Mathlib.MeasureTheory.Integral.Bochner.Set
public import Mathlib.MeasureTheory.Measure.Lebesgue.Basic
public import Mathlib.Analysis.Real.Sqrt

/-!
# BT lattices

A ranked lattice with an action by real shifts, called a BT lattice.
See Paper 7, wave-ranks Wflag:sec:AR3 and Paper 1,
calculus (Relative displacement).
Our convention allows elements outside all scalar windows,
imposing an integrability condition instead.
-/

@[expose] public section

open MeasureTheory
namespace OAI.NumberTheory.Langlands

/-- BT lattice structure. Total units: translation has speed √mass in the d₂ metric. -/
class BT (X : Type*) [Lattice X] [Ranked X] where
  mass : ℝ
  mass_nonneg : 0 ≤ mass
  shift : X → ℝ → X
  shift_zero (x : X) : shift x 0 = x
  shift_shift (x : X) (s t : ℝ) : shift (shift x s) t = shift x (s + t)
  shift_mono {x y} {s t} : x ≤ y → s ≤ t → shift x s ≤ shift y t
  rk_shift (x : X) (t : ℝ) : rk (shift x t) = rk x + mass * t
  integrable_gap (x y : X) : IntegrableOn (fun t => gap y (shift x t)) (Set.Ici 0)

export BT (shift shift_zero shift_shift shift_mono rk_shift)
attribute [simp] BT.shift_zero BT.shift_shift

variable {X : Type*} [Lattice X] [Ranked X] [BT X]

/-- Relative law of displacement *from* x *to* y.
Specified by its calls, it also captures the rank difference and rank metric
in its first moment, and the squared d₂ distance in its second moment.
See `OAI.Geometry.Langlands.displacement_spec` for the characterization.
-/
noncomputable def displacement (x y : X) : Measure ℝ :=
  Classical.epsilon fun μ =>
    IsFiniteMeasure μ ∧
    Integrable (fun t => t ^ 2) μ ∧
    ∀ s, ∫ t, max (t - s) 0 ∂μ = gap y (shift x s)

/-- The d₂ metric, via call integrals. -/
noncomputable def d₂ (x y : X) : ℝ :=
  Real.sqrt (2 * ((∫ t in Set.Ici 0, gap y (shift x t)) + ∫ t in Set.Ici 0, gap x (shift y t)))

/-- Compatibility marker: the usual metric is d₂. -/
class BTMetric (X : Type*) [Lattice X] [Ranked X] [BT X] [MetricSpace X] : Prop where
  dist_eq_d₂ (x y : X) : dist x y = d₂ x y

export BTMetric (dist_eq_d₂)

/-- Bounded shifts condition on x relative to o. -/
def IsScalarBound (o x : X) : Prop :=
  ∃ t, shift o (-t) ≤ x ∧ x ≤ shift o t

/-- Elements bounded between two translates of o. -/
abbrev ScalarBound (o : X) := {x // IsScalarBound o x}

end OAI.NumberTheory.Langlands
