module

public import Mathlib.LinearAlgebra.Matrix.DotProduct

/-!
# Binary row projection

Maps a two-component vector z to repeated scaled copies of z. We use integral
coefficients for family testing and shearing. Thus, despite the name, the
**transpose** is the matrix to think of projecting from several rows down to
a single row.
-/

@[expose] public section

namespace OAI.NumberTheory.BSD.RADCOM.C11
open Matrix

variable {I : Type*}

def rowProj (ε : I → ℤ) : Matrix (I × Fin 2) (Fin 2) ℤ :=
  of fun p j => if p.2 = j then ε p.1 else 0

theorem rowProj_apply (ε : I → ℤ) (p) (j) :
    rowProj ε p j = if p.2 = j then ε p.1 else 0 := rfl

theorem rowProj_mulVec (ε : I → ℤ) (z : Fin 2 → ℤ) (p) :
    (rowProj ε *ᵥ z) p = ε p.1 * z p.2 := by
  simp [rowProj_apply, mulVec, dotProduct, ite_mul]

end OAI.NumberTheory.BSD.RADCOM.C11
