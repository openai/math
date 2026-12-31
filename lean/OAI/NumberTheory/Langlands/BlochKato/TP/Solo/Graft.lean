module

public import OAI.NumberTheory.Langlands.BlochKato.TP.Solo.Mink
public import OAI.NumberTheory.Langlands.BlochKato.TP.Rotor.PreludeRotor
public import Mathlib.LinearAlgebra.Matrix.Kronecker

/-!
# Intertwining broad and solo amplifications
-/

@[expose] public noncomputable section

namespace OAI.NumberTheory.Langlands.BlochKato.TP.Solo

open Matrix
open scoped Kronecker

variable {K : Type} {p : ℕ} [Fact p.Prime]
  {D I J : Type} [Fintype I] [Fintype J] [DecidableEq I] [DecidableEq J]

variable (R : Rotor K p (D × J)) (R' : Rotor K p (D × I)) (x : Matrix I J ℝ)
  (π : Matrix J I ℤ_[p])

structure Graft : Prop where
  x_left : ∃ B : Matrix J I ℝ, B * x = 1
  p_right : ∃ B : Matrix I J ℤ_[p], π * B = 1
  X (z : TimeGroup K) (i j : D) :
    (R'.X z).submatrix (Prod.mk i) (Prod.mk j) * x =
      x * (R.X z).submatrix (Prod.mk i) (Prod.mk j)
  P (g : AbsGal ℚ) (i j : D) :
    π * (R'.P g).submatrix (Prod.mk i) (Prod.mk j) =
      (R.P g).submatrix (Prod.mk i) (Prod.mk j) * π
  mink : Mink x π

variable {R R' x π}

lemma Graft.twist (h : Graft R R' x π) (n : ℕ) :
    Graft (R.twist n) (R'.twist n) x π where
  x_left := h.x_left
  p_right := h.p_right
  mink := h.mink
  X z i j := by
    simp only [Rotor.twist, submatrix_smul, Pi.smul_apply, Matrix.smul_mul, Matrix.mul_smul, h.X]
  P g i j := by
    simp only [Rotor.twist, submatrix_smul, Pi.smul_apply, Matrix.smul_mul, Matrix.mul_smul, h.P]

variable [Fintype D] [DecidableEq D]

omit [DecidableEq I] [DecidableEq J] in
lemma full {S : Type} [Semiring S]
    {N : Matrix (D × I) (D × I) S} {M : Matrix (D × J) (D × J) S} {W : Matrix I J S}
    (h : ∀ i j, N.submatrix (Prod.mk i) (Prod.mk j) * W =
      W * M.submatrix (Prod.mk i) (Prod.mk j)) :
    N * ((1 : Matrix D D S) ⊗ₖ W) = ((1 : Matrix D D S) ⊗ₖ W) * M := by
  ext ⟨i,s⟩ ⟨j,t⟩
  simpa [mul_apply, Fintype.sum_prod_type, kroneckerMap_apply, one_apply, ite_mul, mul_ite] using
    congrArg (fun a : Matrix I J S => a s t) (h i j)

lemma Graft.X_full (h : Graft R R' x π) (z) :
    R'.X z * ((1 : Matrix D D ℝ) ⊗ₖ x) = ((1 : Matrix D D ℝ) ⊗ₖ x) * R.X z :=
  full (h.X z)

lemma Graft.P_full (h : Graft R R' x π) (g) :
    ((1 : Matrix D D ℤ_[p]) ⊗ₖ π) * R'.P g = R.P g * ((1 : Matrix D D ℤ_[p]) ⊗ₖ π) :=
  (full (fun i j => (h.P g i j).symm)).symm

end OAI.NumberTheory.Langlands.BlochKato.TP.Solo
