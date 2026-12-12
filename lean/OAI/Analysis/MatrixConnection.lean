module

public import Mathlib.Analysis.Complex.Basic
public import Mathlib.RingTheory.Derivation.Basic
public import OAI.Analysis.MatrixCalculus

/-! # Connection and discrepancy of a comparison matrix

In a local family, the covariant derivative whose horizontal columns are obtained
from constant columns by the comparison matrix `c` is `d - (dc)c⁻¹`. For a field
derivation `D`, the discrepancy is `c⁻¹ (D(c) - dc(Dx))`.
-/

@[expose] public section
noncomputable section

namespace OAI.Analysis.MatrixConnection

open Matrix
open scoped Matrix.Norms.Elementwise

section Definitions

variable {X : Type*} [AddCommGroup X] [Module ℂ X] [TopologicalSpace X]
variable {ι n : Type*} [DecidableEq n] [Fintype n]

/-- Matrix part of `d - (dc)c⁻¹`. -/
def connection (c : X → Matrix n n ℂ) (x : X) : X →ₗ[ℂ] Matrix n n ℂ where
  toFun v := -(fderiv ℂ c x v * (c x)⁻¹)
  map_add' := by intros; simp only [map_add, add_mul, neg_add]
  map_smul' := by intros; simp only [map_smul, smul_mul_assoc, smul_neg, RingHom.id_apply]

lemma connection_apply (c : X → Matrix n n ℂ) (x v : X) :
    connection c x v = -(fderiv ℂ c x v * (c x)⁻¹) := rfl

/-- Normalized differential discrepancy. -/
def discrepancy (x : ι → ℂ) (c : (ι → ℂ) → Matrix n n ℂ) :
    Derivation ℚ ℂ ℂ →ₗ[ℂ] Matrix n n ℂ where
  toFun D := (c x)⁻¹ * ((c x).map D - fderiv ℂ c x (D ∘ x))
  map_add' D E := by
    change (c x)⁻¹ * ((c x).map D + (c x).map E -
      fderiv ℂ c x (D ∘ x + E ∘ x)) = _
    rw [map_add, add_sub_add_comm, mul_add]
  map_smul' a D := by
    change (c x)⁻¹ * (a • (c x).map D - fderiv ℂ c x (a • (D ∘ x))) = _
    rw [map_smul, ← smul_sub, mul_smul_comm]
    rfl

lemma discrepancy_apply (x : ι → ℂ) (c : (ι → ℂ) → Matrix n n ℂ)
    (D : Derivation ℚ ℂ ℂ) :
    discrepancy x c D = (c x)⁻¹ * ((c x).map D - fderiv ℂ c x (D ∘ x)) := rfl

end Definitions

section Calculus

variable {E : Type*} [NormedAddCommGroup E] [NormedSpace ℂ E]
  {n m : Type*} [DecidableEq n] [Fintype n] [Fintype m]
  {c : E → Matrix n n ℂ} {x : E}

lemma connection_mul_eq_neg {X : Type*} [AddCommGroup X] [Module ℂ X] [TopologicalSpace X]
    {c : X → Matrix n n ℂ} {x : X} (h : IsUnit (c x)) (v : X) :
    connection c x v * c x = -fderiv ℂ c x v := by
  rw [connection_apply, Matrix.neg_mul, Matrix.mul_assoc,
      nonsing_inv_mul _ ((isUnit_iff_isUnit_det _).mp h), Matrix.mul_one]

lemma fderiv_fun_inverse_eq (hc : DifferentiableAt ℂ c x) (h : IsUnit (c x)) (v : E) :
    fderiv ℂ (fun y => (c y)⁻¹) x v = (c x)⁻¹ * connection c x v := by
  rw [fderiv_fun_matrix_inv_apply hc h, connection_apply, Matrix.mul_neg, Matrix.mul_assoc]

lemma fderiv_fun_inv_mul {σ : E → Matrix n m ℂ}
    (hc : DifferentiableAt ℂ c x) (h : IsUnit (c x)) (hσ : DifferentiableAt ℂ σ x) (v : E) :
    fderiv ℂ (fun y => (c y)⁻¹ * σ y) x v =
      (c x)⁻¹ * (fderiv ℂ σ x v + connection c x v * σ x) := by
  rw [fderiv_fun_matrix_mul_apply (OAI.Analysis.DifferentiableAt.matrix_inv hc h) hσ, fderiv_fun_inverse_eq hc h,
      Matrix.mul_add, Matrix.mul_assoc, add_comm]

end Calculus

variable {ι n : Type*} [Fintype ι] [DecidableEq n] [Fintype n]
variable {c : (ι → ℂ) → Matrix n n ℂ} {x : ι → ℂ}

/-- If σ passes through c(x) and obeys the chain rule at x
(e.g. under a chain rule lemma for ℚ-Nash germs), then considering σ in the frame
given by c recovers the discrepancy by ordinary differentiation. -/
lemma discrepancy_eq_fderiv_of_chain {σ : (ι → ℂ) → Matrix n n ℂ}
    (hc : DifferentiableAt ℂ c x) (h : IsUnit (c x))
    (hs : DifferentiableAt ℂ σ x) (he : σ x = c x)
    (D : Derivation ℚ ℂ ℂ) (hd : (σ x).map D = fderiv ℂ σ x (D ∘ x)) :
    discrepancy x c D = fderiv ℂ (fun y => (c y)⁻¹ * σ y) x (D ∘ x) := by
  rw [fderiv_fun_inv_mul hc h hs, ← hd, he, connection_mul_eq_neg h,
      discrepancy_apply, sub_eq_add_neg]

end OAI.Analysis.MatrixConnection
