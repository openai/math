module

public import Mathlib.LinearAlgebra.TensorProduct.Pi
public import Mathlib.LinearAlgebra.Matrix.Kronecker
public import Mathlib.LinearAlgebra.Matrix.Dual

/-!
# Scalar extension, tensors and columns
-/

@[expose] public noncomputable section

namespace OAI.NumberTheory.BirchSwinnertonDyer.BSD.Column

open scoped Matrix Kronecker TensorProduct

variable {R S ι κ ι' κ' : Type*} [CommRing R] [CommRing S]

/-- Column Kronecker product. -/
def kron (x : ι → R) (y : κ → R) : ι × κ → R :=
  fun i => x i.1 * y i.2

lemma kron_apply (x : ι → R) (y : κ → R) (i : ι × κ) :
    kron x y i = x i.1 * y i.2 := rfl

lemma mulVec_kron [Fintype ι] [Fintype κ] (A : Matrix ι' ι R) (B : Matrix κ' κ R)
    (x : ι → R) (y : κ → R) :
    (A ⊗ₖ B) *ᵥ kron x y = kron (A *ᵥ x) (B *ᵥ y) := by
  funext i
  simp only [Matrix.mulVec, dotProduct, kron_apply, Matrix.kroneckerMap_apply,
    Fintype.sum_prod_type, Finset.sum_mul_sum]
  exact Finset.sum_congr rfl fun _ _ => Finset.sum_congr rfl fun _ _ => mul_mul_mul_comm ..

lemma map_mulVec {F : Type*} [FunLike F R S] [RingHomClass F R S] [Fintype ι]
    (f : F) (A : Matrix κ ι R) (x : ι → R) :
    f ∘ (A *ᵥ x) = A.map f *ᵥ (f ∘ x) :=
  funext ((f : R →+* S).map_mulVec A x)

variable [Fintype ι] [DecidableEq ι]

variable (R ι κ) in
/-- Tensor product coordinates. -/
def tensorEquiv : (ι → R) ⊗[R] (κ → R) ≃ₗ[R] (ι × κ → R) :=
  (TensorProduct.comm ..) ≪≫ₗ
    (TensorProduct.piScalarRight R R (κ → R) ι) ≪≫ₗ (LinearEquiv.curry ..).symm

lemma tensorEquiv_tmul (x : ι → R) (y : κ → R) :
    tensorEquiv R ι κ (x ⊗ₜ[R] y) = kron x y := rfl

lemma tensorEquiv_map [Fintype κ] [Fintype ι'] [DecidableEq ι']
    (A : Matrix ι' ι R) (B : Matrix κ' κ R) (t : (ι → R) ⊗[R] (κ → R)) :
    tensorEquiv R _ _ (TensorProduct.map A.mulVecLin B.mulVecLin t) =
      (A ⊗ₖ B) *ᵥ tensorEquiv R ι κ t := by
  induction t with
  | tmul x y => exact (mulVec_kron A B x y).symm
  | add t t' h h' => simp only [LinearMap.map_add, LinearEquiv.map_add, h, h', Matrix.mulVec_add]

variable [Algebra R S]

variable (R S ι) in
/-- Column coordinates after extending scalars. -/
def baseChange : S ⊗[R] (ι → R) ≃ₗ[S] (ι → S) :=
  TensorProduct.piScalarRight R S S ι

lemma baseChange_tmul (s : S) (x : ι → R) :
    baseChange R S ι (s ⊗ₜ[R] x) = s • (algebraMap R S ∘ x) := by
  funext i
  change x i • s = s * _
  rw [Algebra.smul_def, mul_comm]; rfl

lemma baseChange_map [Fintype κ] [DecidableEq κ] (A : Matrix κ ι R)
    (t : S ⊗[R] (ι → R)) :
    baseChange R S κ (A.mulVecLin.baseChange S t) =
      A.map (algebraMap R S) *ᵥ baseChange R S ι t := by
  induction t with
  | tmul s x =>
    rw [LinearMap.baseChange_tmul, baseChange_tmul, baseChange_tmul,
      Matrix.mulVec_smul, ← map_mulVec]
    rfl
  | add t t' h h' => simp only [LinearMap.map_add, LinearEquiv.map_add, h, h', Matrix.mulVec_add]

omit [DecidableEq ι] in
lemma dot_mulVec [Fintype κ] (A : Matrix κ ι R) (x : κ → R) (y : ι → R) :
    x ⬝ᵥ (A *ᵥ y) = (Aᵀ *ᵥ x) ⬝ᵥ y := by
  rw [Matrix.dotProduct_mulVec, Matrix.mulVec_transpose]

end OAI.NumberTheory.BirchSwinnertonDyer.BSD.Column
