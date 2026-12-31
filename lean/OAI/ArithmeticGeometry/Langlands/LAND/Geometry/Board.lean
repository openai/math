module

public import OAI.ArithmeticGeometry.Langlands.LAND.Geometry.Move

/-!
# An approximate board
-/

@[expose] public section

noncomputable section

namespace OAI.ArithmeticGeometry.Langlands.LAND.Geometry

open NumberTheory.Langlands Probability.Langlands

open Equiv (Perm)

variable {C : Ac.{0}} [Tensor C] [Rows C] [QLinear C] (S : LMS C)
variable {α E : Type} [NormedAddCommGroup E]

structure Board (n : ℕ) (I : Type) [Fintype I]
    (v : α → E) (ε : ℝ) (G : Finset (Lock n I)) where
  row : Row C
  plays : (I → α) → S (row.reps (Word n I)) → Prop
  stable {f x} (h : plays f x) (p : Perm I) : plays (permute p f) (S.gate (move n p) x)
  space {f g x y} (hx : plays f x) (hy : plays g y) :
    |dist x y ^ 2 - ∑ i, ‖v (f i) - v (g i)‖ ^ 2| ≤ ε
  gaussian {f x} (h : plays f x) (p : Perm I) (hp : Function.Involutive p) (t : ℝ) (ht : 0 ≤ t) :
    |gap (S.gate (move n p) x) (shift x t) -
      normalCall (dist x (S.gate (move n p) x)) t| ≤ ε
  available (f) : ∃ x, plays f x ∧
    (∀ g, Local (fun i => v (f i) = 0) g → S.gate g x = x) ∧
    (∀ g ∈ G, ∀ a, Local (fun i => v (f i) = a) g → dist x (S.gate g x) ≤ ε)

end OAI.ArithmeticGeometry.Langlands.LAND.Geometry
