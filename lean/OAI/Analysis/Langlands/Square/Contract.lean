module

public import OAI.Analysis.Langlands.Square
public import Mathlib.Analysis.InnerProductSpace.Basic
import Mathlib.LinearAlgebra.BilinearForm.TensorProduct

/-! # Product and contraction for systems of coefficients -/

public section
noncomputable section

namespace OAI.Analysis.Langlands.Square

open scoped TensorProduct

variable {M N : Type*} [AddCommGroup M] [Module ℝ M] [AddCommGroup N] [Module ℝ N]
variable {V W : Type*} [NormedAddCommGroup V] [InnerProductSpace ℝ V]
  [NormedAddCommGroup W] [InnerProductSpace ℝ W]

/-- Contract coefficients over the symmetric product. -/
def contract : M ⊗[ℝ] V →ₗ[ℝ] M ⊗[ℝ] V →ₗ[ℝ] Square ℝ M :=
  LinearMap.compr₂
    (LinearMap.BilinMap.tensorDistrib ℝ ℝ (mul ℝ ⊗ₜ innerₗ V))
    (TensorProduct.rid ..).toLinearMap

@[simp] theorem contract_tmul (a b : M) (v w : V) :
    contract (a ⊗ₜ v) (b ⊗ₜ w) = inner ℝ v w • mul ℝ a b := by
  simp [contract]

theorem map_contract (f : M →ₗ[ℝ] N) (g : V →ₗ[ℝ] W)
    (hg : ∀ v w, inner ℝ (g v) (g w) = inner ℝ v w) (x y) :
    map f (contract x y) = contract (TensorProduct.map f g x) (TensorProduct.map f g y) := by
  induction x <;> simp [*]
  induction y <;> simp [*]

theorem map_contract_id (f : M →ₗ[ℝ] N) (x y : M ⊗[ℝ] V) :
    map f (contract x y) = contract (f.rTensor V x) (f.rTensor V y) :=
  map_contract f .id (by simp) x y

end OAI.Analysis.Langlands.Square
