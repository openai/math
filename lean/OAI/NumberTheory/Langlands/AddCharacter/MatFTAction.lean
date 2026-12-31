module

public import OAI.NumberTheory.Langlands.Tests
public import OAI.NumberTheory.Langlands.MGL.LocalDefs
public import OAI.NumberTheory.Langlands.MGL.MatrixGroupBasic
import OAI.NumberTheory.Langlands.LocalScale

/-!
# Matrix Fourier transform and GL actions
-/

public section

namespace OAI.NumberTheory.Langlands.AddCharacter

open MeasureTheory.Langlands

open MGL _root_.MeasureTheory

variable {K : Type} [NontriviallyNormedField K] [LocalFld K] [MeasurableSpace K] [BorelSpace K]
  {ι : Type} [Fintype ι] {n : ℕ}
  (ψ : AddCharacter K)

open Matrix

private lemma as_trace {κ : Type} [Fintype κ] (f : Matrix ι κ K → ℂ) (Y) :
    ψ.fourierMat f Y =
      ∫ X, (ψ (trace (X * Yᵀ)) : ℂ) * f X ∂(matMeasure ι κ ψ.haar) := rfl

private lemma via {κ : Type} [Fintype κ] (f : Matrix ι κ K → ℂ)
    {u : Matrix ι κ K → Matrix ι κ K} {c : ℝ} {k : ℕ} {Y Y' : Matrix ι κ K}
    (j : HasJacobian (matMeasure ι κ ψ.haar) (matMeasure ι κ ψ.haar) u (c^k))
    (h : ∀ X, trace (u X * Y'ᵀ) = trace (X * Yᵀ)) :
    ψ.fourierMat (fun X => f (u X)) Y = (c:ℂ)⁻¹ ^ k * ψ.fourierMat f Y' := by
  simpa only [h, Complex.real_smul, ← as_trace, ← inv_pow, Complex.ofReal_pow,
    Complex.ofReal_inv] using j.integral (fun X => (ψ (trace (X * Y'ᵀ)) : ℂ) * f X)

lemma fourierMat_mul_right (f : Matrix ι (Fin n) K → ℂ) (g : MGL n K) (Y) :
    ψ.fourierMat (fun X => f (X * g.val)) Y =
      (detNorm g : ℂ)⁻¹ ^ Fintype.card ι * ψ.fourierMat f (Y * (contragredient g).val) := by
  refine via ψ f (jacobian_mul_right _ g) (fun X => ?_)
  rw [Matrix.transpose_mul]
  change trace (X * g.val * ((g⁻¹).val * Yᵀ)) = _
  rw [Matrix.mul_assoc, ← Matrix.mul_assoc g.val, Units.mul_inv, Matrix.one_mul]

lemma fourierMat_mul_left (f : Matrix (Fin n) ι K → ℂ) (g : MGL n K) (Y) :
    ψ.fourierMat (fun X => f (g.val * X)) Y =
      (detNorm g : ℂ)⁻¹ ^ Fintype.card ι * ψ.fourierMat f ((contragredient g).val * Y) := by
  refine via ψ f (jacobian_mul_left _ g) (fun X => ?_)
  rw [Matrix.transpose_mul, Matrix.mul_assoc, trace_mul_comm]
  change trace (X * (Yᵀ * (g⁻¹).val) * g.val) = _
  rw [Matrix.mul_assoc, Matrix.mul_assoc, Units.inv_mul, Matrix.mul_one]

end OAI.NumberTheory.Langlands.AddCharacter
