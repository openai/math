module
public import OAI.NumberTheory.BirchSwinnertonDyer.BSDSpec.Region
public import Mathlib.MeasureTheory.Measure.Typeclasses.Finite
public import Mathlib.MeasureTheory.Constructions.BorelSpace.Complex


@[expose] public noncomputable section

set_option autoImplicit false

namespace OAI.NumberTheory.BirchSwinnertonDyer.BSDSpec.Ports.Disk

open Metric MeasureTheory

namespace Budget

/-- Translated right chart; `translated x 0` is Ω_x. -/
def translated (x : ℂ) (a : ℝ) : Set ℂ :=
  (fun t => x + chartPhi t) '' {t | a < t.re}

def logSize (Y : ℝ) : ℝ :=
  1 + Real.log (2 + |Y|)

/-- Leftward shift parameter L_-. -/
def leftSize (x : ℂ) : ℝ :=
  logSize x.im + max 0 (-x.re)

/-- Half-strip. -/
def strip (a Y H : ℝ) : Set ℂ :=
  {z | a ≤ z.re ∧ |z.im - Y| ≤ H}

/-- Bounds on a positive measure of the given degree, with a common
constant and exponent. -/
structure Bounds (μ : Measure ℂ) (d : ℕ) (C : ℝ) (σ : ℕ) : Prop where
  C_ge : 1 ≤ C
  disk (Y R : ℝ) : C * logSize Y ^ σ ≤ R →
    μ (closedBall ((Y : ℂ) * Complex.I) R) ≤ ENNReal.ofReal (C * R ^ d)
  chart (x : ℂ) (a : ℝ) : 0 ≤ a →
    μ (translated x a) ≤ ENNReal.ofReal (C * leftSize x ^ σ / (1 + a)^4)
  halfStrip (a Y H : ℝ) : 1 ≤ H →
    μ (strip a Y H) ≤ ENNReal.ofReal
      (C * (leftSize ((a : ℂ) + (Y : ℂ) * Complex.I) + Real.sqrt H)^σ)
  far (z : ℂ) : C * logSize z.im ^ σ ≤ z.re →
    μ (closedBall z (z.re / 2)) < 1

end Budget

structure Budget (μ : Measure ℂ) (d : ℕ) : Prop where
  locallyFinite : IsLocallyFiniteMeasure μ
  bounds : ∃ C σ, Budget.Bounds μ d C σ

end OAI.NumberTheory.BirchSwinnertonDyer.BSDSpec.Ports.Disk
