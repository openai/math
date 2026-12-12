module

public import Mathlib.Analysis.Normed.Algebra.MatrixExponential

/-!
# Entrywise complex conjugation of matrices
-/

@[expose] public noncomputable section

namespace OAI.LinearAlgebra

open Matrix
open scoped Matrix.Norms.Operator

variable {n : Type} [Fintype n] [DecidableEq n]

/-- Entrywise conjugation. -/
def entrywiseConj : Matrix n n ℂ →+* Matrix n n ℂ :=
  (starRingEnd ℂ).mapMatrix

lemma star_mulVec_eq_entrywiseConj (M : Matrix n n ℂ) (v : n → ℂ) : star (M *ᵥ v) = entrywiseConj M *ᵥ star v :=
  funext fun _ => (starRingEnd ℂ).map_mulVec M v _

lemma entrywiseConj_entrywiseConj (M : Matrix n n ℂ) : entrywiseConj (entrywiseConj M) = M :=
  Matrix.ext fun _ _ => star_star _

lemma entrywiseConj_smul (z : ℂ) (M : Matrix n n ℂ) : entrywiseConj (z • M) = star z • entrywiseConj M :=
  Matrix.ext fun _ _ => (starRingEnd ℂ).map_mul _ _

lemma continuous_entrywiseConj : Continuous (entrywiseConj (n := n)) :=
  continuous_id.matrix_conjTranspose.matrix_transpose

lemma entrywiseConj_exp (M : Matrix n n ℂ) : entrywiseConj (NormedSpace.exp M) = NormedSpace.exp (entrywiseConj M) :=
  NormedSpace.map_exp _ continuous_entrywiseConj M

end OAI.LinearAlgebra
