module

public import OAI.NumberTheory.Langlands.Tests
import Mathlib.MeasureTheory.Integral.Pi

/-!
# Fourier transform on matrices

Integral formulas, including for simple tensors; this part applies more
generally than archimedean places.
-/

public section

namespace OAI.NumberTheory.Langlands.AddCharacter

open MeasureTheory.Langlands

open Matrix _root_.MeasureTheory

variable {m n : ℕ} {ι κ : Type} [Fintype ι] [Fintype κ]
  {K : Type} [NontriviallyNormedField K] [LocalFld K] [MeasurableSpace K] [BorelSpace K]
  (ψ : AddCharacter K)

lemma fourierMat_eq_fourierVec (f : Matrix ι κ K → ℂ) (y : Matrix ι κ K) :
    ψ.fourierMat f y =
      ψ.fourierVec (f ∘ (matUncurry ι κ K).symm) (matUncurry ι κ K y) := by
  unfold fourierMat fourierVec fourierVecWith
  rw [← (measurePreserving_matUncurry ι κ ψ.haar).integral_comp']
  simp only [Function.comp_apply, MeasurableEquiv.symm_apply_apply, dotProduct, Fintype.sum_prod_type]
  rfl

private lemma coe_prod (x : ι → Circle) : ((∏ i, x i) : Circle) = (∏ i, (x i : ℂ)) :=
  map_prod Circle.coeHom x _

lemma fourierMat_tensor {F : Matrix ι κ K → ℂ} {f : ι → κ → K → ℂ}
    (hF : ∀ x, F x = ∏ i, ∏ j, f i j (x i j)) (y : Matrix ι κ K) :
    ψ.fourierMat F y = ∏ i, ∏ j, ψ.fourier (f i j) (y i j) := by
  rw [fourierMat_eq_fourierVec]
  unfold fourierVec fourierVecWith fourier fourierWith
  have := integral_fintype_prod_eq_prod (μ := fun _ : ι × κ => ψ.haar)
    (fun p x => (ψ (x * y p.1 p.2) : ℂ) * f p.1 p.2 x)
  simp only [Function.comp_apply, hF, dotProduct, ψ.map_sum, coe_prod, Fintype.prod_prod_type,
    ← Finset.prod_mul_distrib] at this ⊢
  exact this

lemma fourierMat_transpose (F : Matrix ι κ K → ℂ) (y : Matrix κ ι K) :
    ψ.fourierMat (fun x => F xᵀ) y = ψ.fourierMat F yᵀ := by
  let e : Matrix ι κ K ≃ᵐ Matrix κ ι K := {
    toFun := transpose, invFun := transpose
    left_inv := transpose_transpose
    right_inv := transpose_transpose
    measurable_toFun := (measurePreserving_matTranspose _ _ ψ.haar).measurable
    measurable_invFun := (measurePreserving_matTranspose _ _ ψ.haar).measurable }
  have h : MeasurePreserving e _ _ := measurePreserving_matTranspose _ _ ψ.haar
  unfold fourierMat
  rw [← h.integral_comp']
  refine integral_congr_ae (Filter.Eventually.of_forall fun x => ?_)
  dsimp only [dotProduct]
  rw [Finset.sum_comm]
  rfl

lemma fourierMat_row
    {F : Matrix (Fin (m+1)) κ K → ℂ} {P : Matrix (Fin m) κ K → ℂ} {f : (κ → K) → ℂ}
    (hF : ∀ x, F x = P (x.submatrix Fin.castSucc id) * f (x (Fin.last m)))
    (y : Matrix (Fin (m+1)) κ K) :
    ψ.fourierMat F y =
      ψ.fourierMat P (y.submatrix Fin.castSucc id) * ψ.fourierVec f (y (Fin.last m)) := by
  let e : Matrix (Fin (m+1)) κ K ≃ᵐ (κ → K) × Matrix (Fin m) κ K :=
    MeasurableEquiv.piFinSuccAbove _ (Fin.last m)
  have h : MeasurePreserving e (matMeasure _ _ ψ.haar)
      ((Measure.pi fun _ => ψ.haar).prod (matMeasure _ _ ψ.haar)) :=
    measurePreserving_piFinSuccAbove (fun _ => Measure.pi fun _ => ψ.haar) _
  unfold fourierMat fourierVec fourierVecWith
  rw [mul_comm, ← integral_prod_mul, ← h.integral_comp']
  refine integral_congr_ae (Filter.Eventually.of_forall fun x => ?_)
  have he : e x = (x (Fin.last m), x.submatrix Fin.castSucc id) := by
    refine Prod.ext rfl (Matrix.ext fun i j => ?_)
    change x (Fin.succAbove _ i) j = _
    rw [Fin.succAbove_last]
    rfl
  dsimp only
  rw [hF, Fin.sum_univ_castSucc, ψ.map_add, he, Circle.coe_mul, mul_mul_mul_comm, mul_comm]
  rfl

lemma fourierMat_col
    {F : Matrix ι (Fin (n+1)) K → ℂ} {P : Matrix ι (Fin n) K → ℂ} {f : (ι → K) → ℂ}
    (hF : ∀ x, F x = P (x.submatrix id Fin.castSucc) * f (x.col (Fin.last n)))
    (y : Matrix ι (Fin (n+1)) K) :
    ψ.fourierMat F y =
      ψ.fourierMat P (y.submatrix id Fin.castSucc) * ψ.fourierVec f (y.col (Fin.last n)) := by
  have := ψ.fourierMat_row (F := fun x => F xᵀ) (P := fun x => P xᵀ) (f := f)
    (fun x => hF xᵀ) yᵀ
  rw [fourierMat_transpose, fourierMat_transpose] at this
  exact this

end OAI.NumberTheory.Langlands.AddCharacter
