module
public import OAI.NumberTheory.Langlands.ArithmeticIntersections.Arith.Place.TailTensorInst
public import OAI.CategoryTheory.Langlands.WindowTensor

/-! # Local comparison kit -/

@[expose] public section
namespace OAI.NumberTheory.Langlands.ArithmeticIntersections.Arith.Place

open CategoryTheory.Langlands

open scoped Ac

variable {R : Arith} [SlopeTensor R] (v : R.Place) [v.Central]

/-- Local torsion has window tensor operations, and enough flat embeddings. -/
class Comparison : Prop where
  products : ∃ _ : StarTensor v.Tors, Nonempty (WindowTensor v.Tors)
  embed {d : ℝ} (X : v.Tors) : Depths.Killed d X →
    ∃ A : R.Bundle, ∃ i : Mor X (win d (v.formal A)), i.Monic

end OAI.NumberTheory.Langlands.ArithmeticIntersections.Arith.Place
