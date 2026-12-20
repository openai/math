module

public import OAI.NumberTheory.BSD.C05.QEmb.Basic
public import Mathlib.LinearAlgebra.Matrix.Determinant.Basic
public import Mathlib.LinearAlgebra.Matrix.Block

/-!
# Determinant scale

Squared Jacobian determinant for invertible axis frames over ℚ.
-/

@[expose] public section

set_option autoImplicit false

noncomputable section

namespace OAI.NumberTheory.BSD.QIso

open Matrix

variable {ι κ σ τ : Type*} {K : Type*}

open Classical in
/-- Squared determinant scale in a rational frame. -/
def scale [Finite ι] [Finite κ] (e : QIso ι κ) : ℚ :=
  letI := Fintype.ofFinite ι
  letI := Fintype.ofFinite κ
  (e.matᵀ * e.mat).det

lemma scale_eq [Fintype ι] [Fintype κ] [DecidableEq ι] (e : QIso ι κ) :
    e.scale = (e.matᵀ * e.mat).det := by
  dsimp only [scale]
  congr!

lemma rect_det_comm [Fintype ι] [Fintype κ] [DecidableEq ι] [DecidableEq κ] [CommRing K]
    (f : ι ≃ κ) (A : Matrix ι κ K) (B : Matrix κ ι K) :
    (A * B).det = (B * A).det := by
  have h : A * B = (A.submatrix _root_.id f) * (B.submatrix f _root_.id) := by
    rw [← Matrix.submatrix_mul _ _ _ _ _ f.bijective]
    rfl
  rw [h, Matrix.det_mul_comm,
    ← Matrix.submatrix_mul _ _ _ _ _ Function.bijective_id,
    Matrix.det_submatrix_equiv_self]

lemma scale_eq' [Fintype ι] [Fintype κ] [DecidableEq κ] (e : QIso ι κ) :
    e.scale = (e.mat * e.matᵀ).det := by
  classical
  exact e.scale_eq.trans (rect_det_comm e.card.some ..)

lemma det_pull [Fintype ι] [Fintype κ] [DecidableEq ι] [DecidableEq κ]
    (e : QIso ι κ) (A : Matrix κ κ ℚ) :
    (e.matᵀ * A * e.mat).det = e.scale * A.det := by
  rw [rect_det_comm e.card.some, ← Matrix.mul_assoc, Matrix.det_mul, ← e.scale_eq']

lemma comp_scale [Finite ι] [Finite κ] [Finite σ]
    (e : QIso κ σ) (d : QIso ι κ) :
    (e.comp d).scale = e.scale * d.scale := by
  classical
  cases nonempty_fintype ι
  cases nonempty_fintype κ
  cases nonempty_fintype σ
  rw [scale_eq, mat_comp, transpose_mul, ← Matrix.mul_assoc, Matrix.mul_assoc _ e.matᵀ,
    d.det_pull, ← e.scale_eq, mul_comm]

@[simp] lemma id_scale [Finite ι] : (id ι).scale = 1 := by
  classical
  cases nonempty_fintype ι
  simp [scale_eq, id_toQEmb, QEmb.mat_id]

lemma scale_sq [Fintype ι] [Fintype κ] [DecidableEq ι]
    (e : QIso ι κ) (f : ι ≃ κ) :
    e.scale = (e.mat.submatrix f _root_.id).det ^ 2 := by
  rw [scale_eq, pow_two, ← Matrix.det_transpose (e.mat.submatrix f _root_.id)]
  nth_rw 2 [Matrix.det_transpose]
  rw [← Matrix.det_mul, transpose_submatrix,
    ← Matrix.submatrix_mul _ _ _ _ _ f.bijective]
  rfl

lemma scale_pos [Finite ι] [Finite κ] (e : QIso ι κ) : 0 < e.scale := by
  classical
  cases nonempty_fintype ι
  cases nonempty_fintype κ
  have h1 : 0 ≤ e.scale := e.scale_sq e.card.some ▸ sq_nonneg _
  apply lt_of_le_of_ne h1
  intro h
  have := e.symm.comp_scale e
  rw [symm_comp, id_scale, ← h, mul_zero] at this
  exact one_ne_zero this

@[simp] lemma reindex_scale [Finite ι] [Finite κ] (f : ι ≃ κ) :
    (reindex f).scale = 1 := by
  classical
  cases nonempty_fintype ι
  cases nonempty_fintype κ
  have h : (reindex f).mat.submatrix f _root_.id = 1 := by
    ext; simp [reindex_toQEmb, QEmb.mat_pad_apply, Matrix.one_apply]
  simp [(reindex f).scale_sq f, h]

lemma symm_scale [Finite ι] [Finite κ] (e : QIso ι κ) :
    e.symm.scale = e.scale⁻¹ := by
  apply eq_inv_of_mul_eq_one_left
  rw [← comp_scale, symm_comp, id_scale]

lemma dual_scale [Finite ι] [Finite κ] (e : QIso ι κ) :
    e.dual.scale = e.scale⁻¹ := by
  classical
  cases nonempty_fintype ι
  cases nonempty_fintype κ
  rw [scale_eq, mat_dual, transpose_transpose, ← e.symm.scale_eq', symm_scale]

@[simp] lemma scale_mul_dual [Finite ι] [Finite κ] (e : QIso ι κ) :
    e.scale * e.dual.scale = 1 := by
  rw [dual_scale, mul_inv_cancel₀ e.scale_pos.ne']

@[simp] lemma block_scale [Finite ι] [Finite κ] [Finite σ] [Finite τ]
    (e : QIso ι σ) (d : QIso κ τ) :
    (e.block d).scale = e.scale * d.scale := by
  classical
  cases nonempty_fintype ι
  cases nonempty_fintype κ
  cases nonempty_fintype σ
  cases nonempty_fintype τ
  simp [scale_eq, block_toQEmb, QEmb.mat_block, fromBlocks_transpose, fromBlocks_multiply]

variable [Field K] [CharZero K]

lemma scale_cast [Fintype ι] [Fintype κ] [DecidableEq ι] (e : QIso ι κ) :
    (e.scale : K) = ((e.M K)ᵀ * e.M K).det := by
  rw [scale_eq]
  change (Rat.castHom K) _ = _
  rw [RingHom.map_det]
  change ((e.matᵀ * e.mat).map (Rat.castHom K)).det = _
  rw [Matrix.map_mul]
  rfl

lemma scale_cast' [Fintype ι] [Fintype κ] [DecidableEq κ] (e : QIso ι κ) :
    (e.scale : K) = (e.M K * (e.M K)ᵀ).det := by
  classical
  exact e.scale_cast.trans (rect_det_comm e.card.some ..)

lemma det_push [Fintype ι] [Fintype κ] [DecidableEq ι] [DecidableEq κ]
    (e : QIso ι κ) (A : Matrix ι ι K) :
    (e.M K * A * (e.M K)ᵀ).det = e.scale * A.det := by
  rw [rect_det_comm e.card.some.symm, ← Matrix.mul_assoc, Matrix.det_mul, ← e.scale_cast]

end OAI.NumberTheory.BSD.QIso
