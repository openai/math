module

public import Mathlib.MeasureTheory.Measure.Haar.OfBasis
public import Mathlib.MeasureTheory.Constructions.BorelSpace.Complex
public import Mathlib.MeasureTheory.Measure.WithDensity
public import Mathlib.Analysis.SpecialFunctions.Trigonometric.Basic

/-! # Limiting intensity of the Bose fluid -/

@[expose] public section

noncomputable section
open MeasureTheory

namespace OAI.NumberTheory.Langlands.Bose

/-- Two-dimensional limiting measure (Λ of Paper I). -/
def liquid : Measure ℂ :=
  volume.withDensity fun z => ENNReal.ofReal (1 / (2 * ‖z‖ ^ 3))

/-- Three-dimensional limiting density at radius r≥0. -/
def kernel3 (r : ℝ) : ℝ :=
  1 / (Real.pi * r ^ 4)

/-- Measure in the temperature plane given by slicing three-dimensional limiting density
at horizontal coordinate zero, used for energy integration. -/
def slice : Measure ℂ :=
  volume.withDensity fun z => ENNReal.ofReal (kernel3 ‖z‖)

end OAI.NumberTheory.Langlands.Bose
