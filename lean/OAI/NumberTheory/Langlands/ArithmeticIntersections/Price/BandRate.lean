module

public import Mathlib.NumberTheory.Harmonic.EulerMascheroni
public import Mathlib.NumberTheory.NumberField.Discriminant.Basic
public import Mathlib.NumberTheory.NumberField.InfinitePlace.Basic

/-!
# Band rate
-/

@[expose] public noncomputable section

namespace OAI.NumberTheory.Langlands.ArithmeticIntersections.Price

open Real NumberField

/-- Archimedean term for band length ℓ. -/
def bandArch (β ℓ : ℝ) : ℝ :=
  let z := ℓ / 2
  (z + β * log (cosh z)) * (cosh z / sinh z) - log (sinh z) -
    β * z - log (4 * π) - eulerMascheroniConstant

variable (K : Type) [Field K] [NumberField K]

/-- Real fraction of embeddings. -/
def beta : ℝ := (InfinitePlace.nrRealPlaces K : ℝ) / Module.finrank ℚ K

/-- Rate in the band price formula. -/
def bandRate (ℓ : ℝ) : ℝ :=
  (log (rootDiscr K) + bandArch (beta K) ℓ) / 2

end OAI.NumberTheory.Langlands.ArithmeticIntersections.Price
