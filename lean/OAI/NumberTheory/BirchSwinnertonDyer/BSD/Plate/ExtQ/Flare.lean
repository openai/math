module

public import OAI.NumberTheory.BirchSwinnertonDyer.BSD.Plate.ExtQ.ExtQ
public import Mathlib.Basic.Complex.Basic

/-!
# Imaginary part (coefficient extension to ℂ)
-/

@[expose] public noncomputable section

namespace OAI.NumberTheory.BirchSwinnertonDyer.BSD.Plate.ExtQ

open scoped TensorProduct ComplexConjugate

variable {V W : Type} [AddCommGroup V] [AddCommGroup W] [Module ℚ V] [Module ℚ W]

/-- Imaginary part (coefficientwise). -/
def imag (x : ℂ ⊗[ℚ] V) : ℂ ⊗[ℚ] V :=
  (2 * Complex.I)⁻¹ • (x - changeV conj x)

@[simp] lemma imag_emb (x : V) : imag (emb ℂ x) = 0 := by simp [imag]

@[simp] lemma imag_add (x y : ℂ ⊗[ℚ] V) : imag (x+y) = imag x + imag y := by
  unfold imag
  rw [map_add, add_sub_add_comm, smul_add]

@[simp] lemma imag_sub (x y : ℂ ⊗[ℚ] V) : imag (x-y) = imag x - imag y := by
  unfold imag
  rw [map_sub, sub_sub_sub_comm, smul_sub]

lemma baseChange_imag (f : V →ₗ[ℚ] W) (x : ℂ ⊗[ℚ] V) :
    f.baseChange ℂ (imag x) = imag (f.baseChange ℂ x) := by
  simp [imag, changeV_baseChange]

lemma row_imag (f : V →ₗ[ℚ] ℚ) (x : ℂ ⊗[ℚ] V) :
    BC.row f (imag x) = (BC.row f x).im := by
  unfold imag
  rw [map_smul, map_sub, row_changeV, smul_eq_mul, ← div_eq_inv_mul]
  exact (Complex.im_eq_sub_conj _).symm

end OAI.NumberTheory.BirchSwinnertonDyer.BSD.Plate.ExtQ
