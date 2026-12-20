module

public import OAI.NumberTheory.BSD.C04.Herm.Norm
public import Mathlib.Algebra.Order.Star.Real
public import OAI.NumberTheory.BSD.C11.G.Plane

/-! # Tests on a real plane (identities) -/

@[expose] public noncomputable section

namespace OAI.NumberTheory.BSD.C11.G.Plane

@[simp] lemma i_false : i false = 0 := rfl
@[simp] lemma j_false : j false = 1 := rfl
@[simp] lemma i_true : i true = 1 := rfl
@[simp] lemma j_true : j true = 0 := rfl
@[simp] lemma i_not (flip : Bool) : i (!flip) = j flip := by cases flip <;> rfl
@[simp] lemma j_not (flip : Bool) : j (!flip) = i flip := by cases flip <;> rfl
@[simp] lemma i_ne_j (flip : Bool) : i flip ≠ j flip := by cases flip <;> decide
@[simp] lemma j_ne_i (flip : Bool) : j flip ≠ i flip := (i_ne_j flip).symm

lemma eq_i_or_j (flip : Bool) (k : Fin 2) : k = i flip ∨ k = j flip := by
  cases flip <;> fin_cases k <;> decide

lemma sum_ij {G : Type*} [AddCommMonoid G] (flip : Bool) (f : Fin 2 → G) :
    ∑ k, f k = f (i flip) + f (j flip) := by
  rw [Fin.sum_univ_two]
  cases flip
  · rfl
  · exact add_comm ..

lemma b_pos : 0 < b := by norm_num [b]
lemma b_lt_one : b < 1 := by norm_num [b]

lemma p_i (flip pos pm : Bool) :
    p flip pos pm (i flip) = if pos then 100 else 99 := by simp [p]

lemma p_j (flip pos pm : Bool) :
    p flip pos pm (j flip) =
      (if pm then 1 else -1) * (if pos then 99 else 100) := by simp [p]

lemma p_coprime (flip pos pm : Bool) :
    IsCoprime (p flip pos pm 0) (p flip pos pm 1) := by
  have h : IsCoprime (p flip pos pm (i flip)) (p flip pos pm (j flip)) := by
    rw [p_i, p_j]
    exact ⟨if pos then 1 else -1, if pm = pos then -1 else 1, by
      cases pos <;> cases pm <;> decide⟩
  cases flip
  · exact h
  · exact h.symm

lemma p_det_ne_zero (flip pm pm' : Bool) :
    p flip true pm 0 * p flip false pm' 1 -
    p flip true pm 1 * p flip false pm' 0 ≠ 0 := by
  cases flip <;> cases pm <;> cases pm' <;> decide

lemma twist_quad_p (flip pos pm : Bool) (N : ℕ) :
    (twist flip N).quad (p flip pos pm) =
    (if pos then 199 else -199) * (N : ℤ) := by
  simp [Herm.quad_eq, twist, Matrix.mulVec, dotProduct,
    sum_ij flip, p_i, p_j]
  cases pos <;> cases pm <;> simp <;> ring

lemma transverse_dotProduct_p (flip pos pm : Bool) :
    transverse flip pos pm ⬝ᵥ (fun k => (p flip pos pm k : ℝ)) = 0 := by
  rw [dotProduct, sum_ij flip, p_i, p_j]
  cases pos <;> cases pm <;> norm_num [transverse, b]

lemma basis_eq_diag (k : Fin 2) :
    basis k = Herm.diag (Pi.single k 1) := by
  ext l m
  simp only [basis, Herm.outer_apply, Pi.single_apply, star_trivial, Herm.diag_apply]
  split_ifs <;> simp_all

lemma basis_nonneg (k : Fin 2) : 0 ≤ basis k := by
  rw [Herm.nonneg_iff, basis_eq_diag, Herm.mat_diag]
  exact Matrix.PosSemidef.diagonal (fun l => by rw [Pi.single_apply]; split <;> simp)

private lemma diagonal (flip : Bool) (c : ℝ) :
    basis (i flip) + c • basis (j flip) = Herm.diag (fun k => if k = i flip then 1 else c) := by
  rw [basis_eq_diag, basis_eq_diag]
  ext l m
  rw [Herm.add_apply, Herm.smul_apply, Herm.diag_apply, Herm.diag_apply, Herm.diag_apply]
  rcases eq_i_or_j flip l with rfl|rfl <;> rcases eq_i_or_j flip m with rfl|rfl <;>
    simp

lemma basis_add_basis (flip : Bool) : basis (i flip) + basis (j flip) = 1 := by
  rw [← one_smul ℝ (basis (j flip)), diagonal]
  ext l m
  simp only [Herm.diag_apply, Herm.one_apply, ite_self]

lemma A_pd (flip : Bool) : (A flip).PD := by
  rw [A, diagonal, Herm.pd_iff, Herm.mat_diag]
  refine Matrix.PosDef.diagonal (fun k => ?_)
  split
  · exact one_pos
  · exact pow_pos b_pos _

lemma B_pd (flip : Bool) : (B flip).PD := by
  rw [B, diagonal, Herm.pd_iff, Herm.mat_diag]
  refine Matrix.PosDef.diagonal (fun k => ?_)
  split
  · exact one_pos
  · exact pow_pos (inv_pos.mpr b_pos) _

lemma A_transverse (flip : Bool) :
    A flip = (2 : ℝ)⁻¹ •
      (Herm.outer (transverse flip false false) + Herm.outer (transverse flip false true)) := by
  rw [A, diagonal]
  ext l m
  simp only [Herm.diag_apply, Herm.smul_apply, Herm.add_apply, Herm.outer_apply, star_trivial]
  rcases eq_i_or_j flip l with rfl|rfl <;> rcases eq_i_or_j flip m with rfl|rfl <;>
    simp [transverse] <;> ring

lemma B_transverse (flip : Bool) :
    B flip = (2 : ℝ)⁻¹ •
      (Herm.outer (transverse flip true false) + Herm.outer (transverse flip true true)) := by
  rw [B, diagonal]
  ext l m
  simp only [Herm.diag_apply, Herm.smul_apply, Herm.add_apply, Herm.outer_apply, star_trivial]
  rcases eq_i_or_j flip l with rfl|rfl <;> rcases eq_i_or_j flip m with rfl|rfl <;>
    simp [transverse] <;> ring

lemma outer_nonneg (x : Fin 2 → ℝ) : 0 ≤ Herm.outer x :=
  Herm.nonneg_iff.mpr (Matrix.posSemidef_vecMulVec_self_star x)

open scoped RealInnerProductSpace

lemma inner_outer (x : Fin 2 → ℝ) (M : Plane) :
    ⟪Herm.outer x, M⟫ = M.quad x := by
  rw [Herm.inner_eq_trace, Matrix.trace_mul_comm, Herm.mat_outer,
    Matrix.mul_vecMulVec, Matrix.trace_vecMulVec, dotProduct_comm, Herm.quad_eq]

lemma inner_basis (k : Fin 2) (M : Plane) : ⟪basis k, M⟫ = M k k := by
  rw [basis, inner_outer, Herm.quad_eq, star_trivial, single_dotProduct, one_mul]
  simp

lemma inner_A (flip : Bool) (M : Plane) :
    ⟪A flip, M⟫ = M (i flip) (i flip) + b^2 * M (j flip) (j flip) := by
  rw [A, inner_add_left, real_inner_smul_left _ M _, inner_basis, inner_basis]

lemma inner_B (flip : Bool) (M : Plane) :
    ⟪B flip, M⟫ = M (i flip) (i flip) + (b⁻¹)^2 * M (j flip) (j flip) := by
  rw [B, inner_add_left, real_inner_smul_left _ M _, inner_basis, inner_basis]

end OAI.NumberTheory.BSD.C11.G.Plane
