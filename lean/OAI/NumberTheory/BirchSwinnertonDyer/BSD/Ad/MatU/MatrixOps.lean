module

public import OAI.NumberTheory.BirchSwinnertonDyer.BSD.Ad.Matrix

/-! Operations on index sets: reindex, permutation, diagonal, scalar
and Kronecker. Matrices act on column vectors, permutation matrix of
`σ` sends basis `x` to basis `σ x`. -/

public section
noncomputable section

namespace OAI.NumberTheory.BirchSwinnertonDyer.BSD.Ad.MatU

open Topology Filter
open scoped _root_.Matrix Matrix.Norms.Elementwise Kronecker

variable {G H K : Type*} [Finite G] [Finite H] [Finite K]
variable (e : G ≃ H) (u v : MatU G)

/-- Relabel. -/
def reindex : MatU H := by
  classical
  letI := Fintype.ofFinite G
  letI := Fintype.ofFinite H
  exact ofDet (u.mat.submatrix e.symm e.symm)
    (by rw [Matrix.det_submatrix_equiv_self]; simp)

@[simp] theorem mat_reindex : (u.reindex e).mat = u.mat.submatrix e.symm e.symm := by rfl

@[simp] theorem det_reindex : (u.reindex e).det = u.det := by
  classical
  let := Fintype.ofFinite G
  let := Fintype.ofFinite H
  rw [det_eq, mat_reindex, Matrix.det_submatrix_equiv_self, ← det_eq]

@[simp] theorem reindex_one : (1 : MatU G).reindex e = 1 := by
  classical
  apply MatU.ext
  simp [mat_one]

theorem reindex_mul : (u*v).reindex e = u.reindex e * v.reindex e := by
  let := Fintype.ofFinite G
  let := Fintype.ofFinite H
  apply MatU.ext
  simp [mat_mul, Matrix.submatrix_mul_equiv]

theorem reindex_inv : u⁻¹.reindex e = (u.reindex e)⁻¹ :=
  eq_inv_of_mul_eq_one_left (by simp [← reindex_mul])

@[simp] theorem reindex_refl : u.reindex (Equiv.refl G) = u :=
  MatU.ext (by ext; simp)

theorem reindex_trans (f : H ≃ K) : u.reindex (e.trans f) = (u.reindex e).reindex f :=
  MatU.ext (by ext; simp)

@[simp] theorem reindex_symm_reindex : (u.reindex e).reindex e.symm = u := by
  simp [← reindex_trans]

@[simp] theorem reindex_reindex_symm (w : MatU H) :
    (w.reindex e.symm).reindex e = w := reindex_symm_reindex e.symm w

@[simp] theorem bound_reindex {a : ℝ} : (u.reindex e).Bound a ↔ u.Bound a := by
  simp [Bound, ← reindex_inv]

theorem Bound.reindex {a : ℝ} {u : MatU G} (hu : u.Bound a) : (u.reindex e).Bound a :=
  (bound_reindex e u).mpr hu

theorem Unitary.reindex {u : MatU G} (hu : u.Unitary) : (u.reindex e).Unitary := by
  simp [Unitary, ← reindex_inv, hu.mat_inv, Matrix.conjTranspose_submatrix]

@[simp] theorem unitary_reindex : (u.reindex e).Unitary ↔ u.Unitary :=
  ⟨fun h => by simpa using h.reindex e.symm, fun h => h.reindex e⟩

@[simp] theorem dist_reindex : dist (u.reindex e) (v.reindex e) = dist u v := by
  refine le_antisymm ((dist_le_iff _ _ dist_nonneg).mpr ?_)
    ((dist_le_iff _ _ dist_nonneg).mpr fun i j => ?_)
  · intro i j
    simpa using entry_le_dist u v (e.symm i) (e.symm j)
  · simpa using entry_le_dist (u.reindex e) (v.reindex e) (e i) (e j)

theorem isometry_reindex : Isometry (reindex e) :=
  Isometry.of_dist_eq (dist_reindex e)

@[fun_prop] theorem continuous_reindex : Continuous (reindex e) :=
  (isometry_reindex e).continuous

section Perm
variable (σ τ : G ≃ G)

/-- Permutation matrix, acting on columns. -/
def perm : MatU G := by
  classical
  letI := Fintype.ofFinite G
  refine ofIso ((1 : Matrix G G ℂ).submatrix (Equiv.refl G) σ) ?_
  rw [Matrix.conjTranspose_submatrix, Matrix.submatrix_mul_equiv]
  simp

theorem mat_perm [D : DecidableEq G] :
    (perm σ).mat = (1 : Matrix G G ℂ).submatrix (Equiv.refl G) σ := by
  rw [Subsingleton.elim D (Classical.typeDecidableEq G)]
  unfold MatU.perm
  rfl

theorem perm_apply [DecidableEq G] (i j) :
    (perm σ).mat i j = if i = σ j then 1 else 0 := by
  simp [mat_perm, Matrix.one_apply]

@[simp] theorem Unitary.perm : (perm σ).Unitary := by
  unfold MatU.perm
  classical
  let := Fintype.ofFinite G
  apply Unitary.ofIso

@[simp] theorem perm_refl : perm (Equiv.refl G) = 1 :=
  MatU.ext (by classical simp [mat_perm, mat_one])

@[simp] theorem mul_perm_apply (i j) : (u * perm σ).mat i j = u.mat i (σ j) := by
  classical
  let := Fintype.ofFinite G
  simp [mat_mul, Matrix.mul_apply, perm_apply]

theorem perm_trans : perm (σ.trans τ) = perm τ * perm σ := by
  classical
  ext
  simp [perm_apply]

theorem perm_symm : perm σ.symm = (perm σ)⁻¹ :=
  eq_inv_of_mul_eq_one_left (by simp [← perm_trans])

@[simp] theorem perm_mul_apply (i j) : (perm σ * u).mat i j = u.mat (σ.symm i) j := by
  classical
  let := Fintype.ofFinite G
  simp [mat_mul, Matrix.mul_apply, perm_apply, ← Equiv.symm_apply_eq]

theorem perm_mul : perm σ * u = u.reindex σ * perm σ := by
  ext
  simp

theorem conj_perm : perm σ * u * (perm σ)⁻¹ = u.reindex σ := by
  rw [perm_mul, mul_inv_cancel_right]

theorem perm_reindex :
    (perm σ).reindex e = perm ((e.symm.trans σ).trans e) := by
  classical
  ext
  simp [perm_apply, Equiv.symm_apply_eq]

end Perm

section Diag
variable (d f : G → ℂˣ)

/-- Diagonal unit. -/
def diag : MatU G := by
  classical
  letI := Fintype.ofFinite G
  refine ofDet (Matrix.diagonal fun i => (d i : ℂ)) ?_
  rw [Matrix.det_diagonal]
  exact Finset.prod_ne_zero_iff.mpr fun i _ => (d i).ne_zero

theorem mat_diag [D : DecidableEq G] :
    (diag d).mat = Matrix.diagonal (fun i => (d i : ℂ)) := by
  rw [Subsingleton.elim D (Classical.typeDecidableEq G)]
  rfl

theorem diag_apply [DecidableEq G] (i j) :
    (diag d).mat i j = if i = j then (d i : ℂ) else 0 := by
  rw [mat_diag, Matrix.diagonal_apply]

@[simp] theorem diag_apply_same (i) : (diag d).mat i i = d i := by
  classical simp [diag_apply]

@[simp] theorem diag_apply_ne {i j} (h : i ≠ j) : (diag d).mat i j = 0 := by
  classical simp [diag_apply, h]

theorem diag_injective : Function.Injective (diag (G := G)) := fun d f h =>
  funext fun i => Units.ext (by rw [← diag_apply_same, ← diag_apply_same, h])

@[simp] theorem mul_diag_apply (i j) : (u * diag d).mat i j = u.mat i j * d j := by
  classical
  let := Fintype.ofFinite G
  simp [mat_mul, mat_diag]

@[simp] theorem diag_mul_apply (i j) : (diag d * u).mat i j = (d i : ℂ) * u.mat i j := by
  classical
  let := Fintype.ofFinite G
  simp [mat_mul, mat_diag]

@[simp] theorem diag_one : diag (fun _ : G => 1) = 1 := by
  classical
  ext
  simp [diag_apply, mat_one, Matrix.one_apply]

@[simp] theorem diag_one' : diag (1 : G → ℂˣ) = 1 := diag_one

theorem diag_mul : diag (fun i => d i * f i) = diag d * diag f := by
  classical
  ext i j
  rw [mul_diag_apply]
  by_cases h : i = j <;> simp [h]

theorem diag_mul' : diag (d*f) = diag d * diag f := diag_mul d f

theorem diag_inv : diag (fun i => (d i)⁻¹) = (diag d)⁻¹ :=
  eq_inv_of_mul_eq_one_left (by simp [← diag_mul])

theorem diag_inv' : diag d⁻¹ = (diag d)⁻¹ := diag_inv d

theorem diag_pow (n : ℕ) : diag (fun i => d i ^ n) = diag d ^ n := by
  induction n <;> simp [pow_succ, diag_mul, *]

theorem diag_comm : Commute (diag d) (diag f) :=
  show _ = _ by rw [← diag_mul', ← diag_mul', mul_comm]

theorem reindex_diag : (diag d).reindex e = diag (fun i => d (e.symm i)) := by
  classical
  ext
  simp [diag_apply]

theorem det_diag [Fintype G] : (diag d).det = ∏ i, (d i : ℂ) := by
  classical simp [det_eq, mat_diag]

@[simp] theorem bound_diag (a : ℝ) :
    (diag d).Bound a ↔ ∀ i, |Real.log ‖(d i : ℂ)‖| ≤ a := by
  classical
  rw [Bound, ← diag_inv, mat_diag, mat_diag,
    Matrix.opNorm_diagonal_le _ (Real.exp_pos _).le,
    Matrix.opNorm_diagonal_le _ (Real.exp_pos _).le, ← forall_and]
  refine forall_congr' fun i => ?_
  have hp : 0 < ‖(d i : ℂ)‖ := norm_pos_iff.mpr (d i).ne_zero
  simp only [Units.val_inv_eq_inv_val, norm_inv, ← Real.log_le_iff_le_exp hp,
    ← Real.log_le_iff_le_exp (inv_pos.mpr hp), Real.log_inv]
  rw [abs_le, and_comm, neg_le]

theorem Bound.diag {d : G → ℂˣ} {a : ℝ} (h : ∀ i, |Real.log ‖(d i : ℂ)‖| ≤ a) :
    (diag d).Bound a := (bound_diag d a).mpr h

@[simp] theorem unitary_diag :
    (diag d).Unitary ↔ ∀ i, ‖(d i : ℂ)‖ = 1 := by
  constructor
  · intro h i
    have hp : 0 < ‖(d i : ℂ)‖ := norm_pos_iff.mpr (d i).ne_zero
    have h₁ := (bound_diag d 0).mp h.bound i
    rw [← Real.exp_log hp, abs_nonpos_iff.mp h₁, Real.exp_zero]
  · intro h
    classical
    rw [Unitary, ← diag_inv]
    ext i j
    by_cases h' : i = j
    · simp [h', Complex.inv_eq_conj (h j)]
    · simp [h', Ne.symm h']

theorem Unitary.diag {d : G → ℂˣ} (h : ∀ i, ‖(d i : ℂ)‖ = 1) :
    (diag d).Unitary := (unitary_diag d).mpr h

@[fun_prop] theorem continuous_diag : Continuous (diag (G := G)) := by
  classical
  rw [continuous_iff]
  simp only [mat_diag]
  fun_prop

theorem dist_diag_le_iff {r : ℝ} (hr : 0 ≤ r) :
    dist (diag d) (diag f) ≤ r ↔ ∀ i, ‖(d i : ℂ) - (f i : ℂ)‖ ≤ r := by
  rw [dist_le_iff _ _ hr]
  refine ⟨fun h i => by simpa using h i i, fun h i j => ?_⟩
  by_cases e : i = j
  · simpa [e] using h j
  · simpa [e]

end Diag

section Scalar
variable (z w : ℂˣ)

variable (G) in
/-- Scalar unit. -/
@[expose] def scalar : MatU G := diag (fun _ => z)

theorem mat_scalar [DecidableEq G] :
    (scalar G z).mat = (z : ℂ) • (1 : Matrix G G ℂ) := by
  ext
  simp [scalar, diag_apply, Matrix.one_apply]

@[simp] theorem mat_scalar_mul : (scalar G z * u).mat = (z : ℂ) • u.mat := by
  ext; simp [scalar]

@[simp] theorem mat_mul_scalar : (u * scalar G z).mat = (z : ℂ) • u.mat := by
  ext; simp [scalar, mul_comm (z : ℂ)]

theorem scalar_comm : Commute (scalar G z) u := MatU.ext (by simp)

@[simp] theorem reindex_scalar : (scalar G z).reindex e = scalar H z :=
  reindex_diag e _

theorem scalar_mul : scalar G (z*w) = scalar G z * scalar G w :=
  diag_mul (fun _ => z) (fun _ => w)

@[simp] theorem scalar_one : scalar G 1 = 1 := diag_one

theorem scalar_inv : scalar G z⁻¹ = (scalar G z)⁻¹ := diag_inv (fun _ => z)

theorem scalar_pow (n : ℕ) : scalar G (z^n) = (scalar G z)^n :=
  diag_pow (fun _ => z) n

theorem Bound.scalar {z : ℂˣ} {a : ℝ} (h : |Real.log ‖(z : ℂ)‖| ≤ a) :
    (scalar G z).Bound a := Bound.diag (fun _ => h)

theorem Unitary.scalar {z : ℂˣ} (h : ‖(z : ℂ)‖ = 1) : (scalar G z).Unitary :=
  Unitary.diag (fun _ => h)

@[simp] theorem det_scalar : (scalar G z).det = (z : ℂ) ^ Nat.card G := by
  let := Fintype.ofFinite G
  simp [scalar, det_diag, Nat.card_eq_fintype_card]

@[fun_prop] theorem continuous_scalar : Continuous (scalar G) := by
  unfold scalar; fun_prop

end Scalar

section Kron
variable (w z : MatU H)

/-- Tensor product. -/
def kron : MatU (G × H) := by
  classical
  letI := Fintype.ofFinite G
  letI := Fintype.ofFinite H
  exact ofDet (u.mat ⊗ₖ w.mat) (by simp [Matrix.det_kronecker])

@[simp] theorem mat_kron : (u.kron w).mat = u.mat ⊗ₖ w.mat := by rfl

theorem kron_apply (i j) :
    (u.kron w).mat i j = u.mat i.1 j.1 * w.mat i.2 j.2 := by simp

theorem mul_kron_mul : (u*v).kron (w*z) = u.kron w * v.kron z := by
  let := Fintype.ofFinite G
  let := Fintype.ofFinite H
  apply MatU.ext
  simp [mat_mul, Matrix.mul_kronecker_mul]

@[simp] theorem one_kron_one : (1 : MatU G).kron (1 : MatU H) = 1 := by
  classical
  apply MatU.ext
  simp [mat_one]

theorem inv_kron_inv : u⁻¹.kron w⁻¹ = (u.kron w)⁻¹ :=
  eq_inv_of_mul_eq_one_left (by simp [← mul_kron_mul])

@[simp] theorem det_kron :
    (u.kron w).det = u.det ^ Nat.card H * w.det ^ Nat.card G := by
  classical
  let := Fintype.ofFinite G
  let := Fintype.ofFinite H
  simp [det_eq, Matrix.det_kronecker, Nat.card_eq_fintype_card]

theorem Bound.kron {u : MatU G} {w : MatU H} {a b : ℝ} (hu : u.Bound a) (hw : w.Bound b) :
    (u.kron w).Bound (a+b) := by
  rw [Bound, ← inv_kron_inv, mat_kron, mat_kron, Matrix.opNorm_kronecker,
    Matrix.opNorm_kronecker, Real.exp_add]
  exact ⟨mul_le_mul hu.1 hw.1 (Matrix.opNorm_nonneg _) (Real.exp_pos _).le,
    mul_le_mul hu.2 hw.2 (Matrix.opNorm_nonneg _) (Real.exp_pos _).le⟩

theorem Unitary.kron {u : MatU G} {w : MatU H} (hu : u.Unitary) (hw : w.Unitary) :
    (u.kron w).Unitary := by
  simp [Unitary, ← inv_kron_inv, hu.mat_inv, hw.mat_inv, Matrix.conjTranspose_kronecker]

theorem diag_kron_diag (d : G → ℂˣ) (f : H → ℂˣ) :
    (diag d).kron (diag f) = diag (fun i => d i.1 * f i.2) := by
  classical
  ext ⟨i,j⟩ ⟨k,l⟩
  simp [diag_apply, ite_and]
  split_ifs <;> rfl

theorem diag_kron_one (d : G → ℂˣ) :
    (diag d).kron (1 : MatU H) = diag (fun i => d i.1) := by
  simpa using diag_kron_diag d (fun _ : H => 1)

theorem one_kron_diag (d : H → ℂˣ) :
    (1 : MatU G).kron (diag d) = diag (fun i => d i.2) := by
  simpa using diag_kron_diag (fun _ : G => 1) d

theorem perm_kron_perm (σ : G ≃ G) (τ : H ≃ H) :
    (perm σ).kron (perm τ) = perm (σ.prodCongr τ) := by
  classical
  ext ⟨i,j⟩ ⟨k,l⟩
  simp [perm_apply, ite_and]
  split_ifs <;> rfl

theorem reindex_kron {K L : Type*} [Finite K] [Finite L] (e : G ≃ K) (f : H ≃ L) :
    (u.kron w).reindex (e.prodCongr f) = (u.reindex e).kron (w.reindex f) := by
  ext; simp

theorem kron_assoc (z : MatU K) :
    ((u.kron w).kron z).reindex (Equiv.prodAssoc _ _ _) = u.kron (w.kron z) := by
  ext; simp [mul_assoc]

theorem kron_swap : (u.kron w).reindex (Equiv.prodComm _ _) = w.kron u := by
  ext; simp [mul_comm]

theorem scalar_kron_scalar (a b : ℂˣ) :
    (scalar G a).kron (scalar H b) = scalar _ (a*b) :=
  diag_kron_diag (fun _ => a) (fun _ => b)

@[simp] theorem scalar_kron_one (a : ℂˣ) :
    (scalar G a).kron (1 : MatU H) = scalar _ a :=
  diag_kron_one (fun _ => a)

@[simp] theorem one_kron_scalar (a : ℂˣ) :
    (1 : MatU G).kron (scalar H a) = scalar _ a :=
  one_kron_diag (fun _ => a)

@[fun_prop] theorem continuous_kron :
    Continuous (fun p : MatU G × MatU H => p.1.kron p.2) := by
  rw [continuous_iff]
  refine continuous_matrix fun i j => ?_
  simp only [kron_apply]
  fun_prop

end Kron
end OAI.NumberTheory.BirchSwinnertonDyer.BSD.Ad.MatU
