module
public import OAI.NumberTheory.BirchSwinnertonDyer.BSDSpec.RegImage.Matrix
public import Mathlib.Algebra.Polynomial.Eval.Defs

/-!
# Transfer of invertible matrices
-/

@[expose] public section

noncomputable section

set_option autoImplicit false

namespace OAI.NumberTheory.BirchSwinnertonDyer.BSDSpec.RegImage

open Polynomial

variable (R : Type) [CommRing R] [Algebra ℚ R]

/-- Specifies a transfer homomorphism `F` via its specialization to the diagonal,
up to polynomial homotopy through homomorphisms.
At 0 this specialization; at 1, two copies plus an identity block. -/
def Teleport {r w : ℕ} (F : SquareGL R r →* SquareGL (SymPair R) (r + r + w)) : Prop :=
  ∃ H : SquareGL R r →* SquareGL R[X] (r + r + w),
    (∀ g, SquareGL.map (evalRingHom 0) _ (H g) =
      SquareGL.map (symPairDiag R).toRingHom _ (F g)) ∧
    ∀ g, SquareGL.map (evalRingHom 1) _ (H g) =
      SquareGL.block R _ w (SquareGL.twice R r g, 1)

def Transfers : Prop :=
  ∀ r, ∃ w, ∃ F : SquareGL R r →* SquareGL (SymPair R) (r + r + w), Teleport R F

end OAI.NumberTheory.BirchSwinnertonDyer.BSDSpec.RegImage
