module

public import OAI.NumberTheory.Langlands.ArithmeticIntersections.Sep.Tri.ExistDefs
public import OAI.NumberTheory.Langlands.ArithmeticIntersections.Sep.ShuffleBounds

/-!
# Size bounds on arrays
-/

@[expose] public section

set_option autoImplicit false

noncomputable section
namespace OAI.NumberTheory.Langlands.ArithmeticIntersections.Sep

open Matrix
open scoped Classical
variable {F : Type} [Field F] {R C R' C' : ℕ+ → Type} {B B' : Type}

/-- Conditions on a family of three-legged arrays, over a fixed bath alphabet.

The splitting always pays the fast rate; in particular smallness of the matrix
does not require smallness of a splitting.
-/
structure Prepared [∀ K, Fintype (C K)] (r : GrowthRate)
    (X : ∀ K, Tri F (R K) B (C K)) : Prop where
  size : SizeBD C
  bd : MatBD r (fun K => (X K).mat)
  score : ∃ d : ℝ, ∀ K j, |(X K).score j| ≤ d
  split : ∃ M : ∀ K, Matrix (C K) (R K × B) F,
    MatBD .fast M ∧ ∀ K, (X K).mat * M K = 1

end OAI.NumberTheory.Langlands.ArithmeticIntersections.Sep
