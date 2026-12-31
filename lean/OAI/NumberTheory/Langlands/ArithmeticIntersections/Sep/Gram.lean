module

public import Mathlib.Algebra.BigOperators.Expect
public import Mathlib.Analysis.SpecialFunctions.Log.Basic
public import Mathlib.NumberTheory.NumberField.InfinitePlace.Embeddings
public import Mathlib.LinearAlgebra.Matrix.Symmetric

/-!
# Archimedean Gram log-volume (row version)
-/

@[expose] public section

noncomputable section
namespace OAI.NumberTheory.Langlands.ArithmeticIntersections.Sep

open Filter
open scoped BigOperators Matrix Classical Topology
set_option autoImplicit false

variable {m n : Type} [Fintype m] [Fintype n]

/-- Log Euclidean volume of rows. Only meaningful when rows are independent. -/
def logGram (A : Matrix m n ℂ) : ℝ :=
  Real.log ‖(A * Aᴴ).det‖ / 2

/-- Embedding-average log volume of rows. -/
def archGram {F : Type} [Field F] [NumberField F] (A : Matrix m n F) : ℝ :=
  𝔼 σ : F →+* ℂ, logGram (A.map σ)

end OAI.NumberTheory.Langlands.ArithmeticIntersections.Sep
