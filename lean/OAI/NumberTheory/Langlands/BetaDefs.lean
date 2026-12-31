module

public import OAI.NumberTheory.Langlands.IsSparse.SparseDefs
public import Mathlib.MeasureTheory.Measure.Lebesgue.Basic
public import Mathlib.MeasureTheory.Measure.WithDensity

/-! # Positive measures in the explicit formula -/

@[expose] public section
noncomputable section

namespace OAI.NumberTheory.Langlands

open Set MeasureTheory

/-- Continuous density on (0, ∞), archimedean term of the explicit formula. -/
def archDensity (a x : ℝ) : ℝ := Real.exp (-a*x) / (1 - Real.exp (-2*x))

/-- Archimedean part of β (or generalization for `a ≠ 1/2`). Not finite near zero. -/
def archMeasure (a : ℝ) : Measure ℝ :=
  (volume.restrict (Ioi 0)).withDensity (fun x ↦ ENNReal.ofReal (archDensity a x))

/-- Prime-power part restricted to primes in `S`. -/
def primeMeasure (S : Set Nat.Primes) : Measure ℝ :=
  Measure.sum (fun m : {m : Nat.Primes × ℕ+ // m.1 ∈ S} ↦
    ENNReal.ofReal (primeWeight m) • Measure.dirac (primeTime m))

/-- β_S from P1 theorem `modes:residual`. -/
def betaMeasure (S : Set Nat.Primes) : Measure ℝ :=
  archMeasure (1/2) + primeMeasure S

end OAI.NumberTheory.Langlands
