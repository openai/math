module

public import OAI.NumberTheory.BirchSwinnertonDyer.BSD.Ad.MatU.MatrixOps
import OAI.NumberTheory.BirchSwinnertonDyer.Matrix.API

/-! Block-controlled matrix units. `block f` is the matrix acting on
the second label controlled by the first.

Also: a weak SVD helper, especially for blockwise applications. -/

public section
noncomputable section

namespace OAI.NumberTheory.BirchSwinnertonDyer.BSD.Ad.MatU

open _root_.OAI.NumberTheory.BirchSwinnertonDyer

open Topology Filter
open scoped _root_.Matrix Matrix.Norms.Elementwise Kronecker

variable {X Y G H : Type*} [Finite X] [Finite Y] [Finite G] [Finite H]
variable (f g : X → MatU G)

/-- Conditional matrix. -/
def block : MatU (X × G) := by
  classical
  letI := Fintype.ofFinite G
  letI := Fintype.ofFinite X
  refine ofDet ((Matrix.blockDiagonal fun i => (f i).mat).submatrix
    (Equiv.prodComm X G) (Equiv.prodComm X G)) ?_
  rw [Matrix.det_submatrix_equiv_self, Matrix.det_blockDiagonal]
  exact Finset.prod_ne_zero_iff.mpr fun i _ => (f i).det_mat_ne_zero

theorem mat_block [D : DecidableEq X] :
    (block f).mat = (Matrix.blockDiagonal fun i => (f i).mat).submatrix
      (Equiv.prodComm X G) (Equiv.prodComm X G) := by
  rw [Subsingleton.elim D (Classical.typeDecidableEq X)]
  rfl

theorem block_apply [DecidableEq X] (i j) :
    (block f).mat i j = if i.1 = j.1 then (f i.1).mat i.2 j.2 else 0 := by
  simp [mat_block, Matrix.blockDiagonal_apply]

@[simp] theorem block_apply_eq (x i j) :
    (block f).mat (x,i) (x,j) = (f x).mat i j := by
  classical simp [block_apply]

@[simp] theorem block_apply_ne {i j : X × G} (h : i.1 ≠ j.1) :
    (block f).mat i j = 0 := by
  classical simp [block_apply, h]

theorem block_injective : Function.Injective (block (X := X) (G := G)) := by
  intro f g h
  funext x
  ext i j
  rw [← block_apply_eq f, h, block_apply_eq]

theorem det_block [Fintype X] : (block f).det = ∏ x, (f x).det := by
  classical
  let := Fintype.ofFinite G
  simp only [det_eq, mat_block, Matrix.det_submatrix_equiv_self, Matrix.det_blockDiagonal]

theorem block_mul : block (fun x => f x * g x) = block f * block g := by
  classical
  let := Fintype.ofFinite G
  let := Fintype.ofFinite X
  apply MatU.ext
  simp only [mat_block, mat_mul, Matrix.blockDiagonal_mul, Matrix.submatrix_mul_equiv]

theorem block_mul' : block (f*g) = block f * block g := block_mul f g

theorem block_const (u : MatU G) :
    block (fun _ : X => u) = (1 : MatU X).kron u := by
  classical
  ext
  simp [block_apply, mat_one, Matrix.one_apply]

@[simp] theorem block_one : block (fun _ : X => (1 : MatU G)) = 1 := by
  simp [block_const]

@[simp] theorem block_one' : block (1 : X → MatU G) = 1 := block_one

theorem block_inv : block (fun x => (f x)⁻¹) = (block f)⁻¹ :=
  eq_inv_of_mul_eq_one_left (by simp [← block_mul])

theorem block_inv' : block f⁻¹ = (block f)⁻¹ := block_inv f

theorem block_pow (n : ℕ) : block (fun x => f x ^ n) = block f ^ n := by
  induction n <;> simp [pow_succ, block_mul, *]

theorem opNorm_block_le_iff {r : ℝ} (hr : 0 ≤ r) :
    (block f).mat.opNorm ≤ r ↔ ∀ x, (f x).mat.opNorm ≤ r := by
  classical
  let e := Equiv.sigmaEquivProd X G
  rw [← Matrix.opNorm_submatrix_equiv _ e e,
    ← Matrix.opNorm_blockDiagonal'_le_iff (fun x => (f x).mat) hr]
  rw [show (block f).mat.submatrix e e = Matrix.blockDiagonal' (fun x => (f x).mat) from ?_]
  ext ⟨x,i⟩ ⟨y,j⟩
  simp [Matrix.blockDiagonal'_apply, block_apply, e]

@[simp] theorem bound_block (a : ℝ) : (block f).Bound a ↔ ∀ x, (f x).Bound a := by
  simp only [Bound, ← block_inv, opNorm_block_le_iff _ (Real.exp_pos _).le, forall_and]

theorem Bound.block {a : ℝ} {f : X → MatU G} (h : ∀ x, (f x).Bound a) :
    (block f).Bound a := (bound_block f a).mpr h

@[simp] theorem unitary_block : (block f).Unitary ↔ ∀ x, (f x).Unitary := by
  rw [Unitary, ← block_inv]
  constructor
  · intro h x
    rw [Unitary]
    ext i j
    simpa using congrArg (fun m => m (x,i) (x,j)) h
  · intro h
    classical
    ext ⟨x,i⟩ ⟨y,j⟩
    by_cases e : x = y
    · simp [e, (h y).mat_inv]
    · simp [e, Ne.symm e]

theorem Unitary.block {f : X → MatU G} (h : ∀ x, (f x).Unitary) :
    (block f).Unitary := (unitary_block f).mpr h

theorem dist_block_le_iff {r : ℝ} (hr : 0 ≤ r) :
    dist (block f) (block g) ≤ r ↔ ∀ x, dist (f x) (g x) ≤ r := by
  classical
  simp only [dist_le_iff _ _ hr]
  constructor
  · intro h x i j
    simpa using h (x,i) (x,j)
  · rintro h ⟨x,i⟩ ⟨y,j⟩
    by_cases e : x = y
    · simpa [e] using h y i j
    · simpa [block_apply, e]

theorem isometry_block [Fintype X] : Isometry (block (X := X) (G := G)) := by
  apply Isometry.of_dist_eq
  intro f g
  apply le_antisymm
  · rw [dist_block_le_iff _ _ dist_nonneg, ← dist_pi_le_iff dist_nonneg]
  · rw [dist_pi_le_iff dist_nonneg, ← dist_block_le_iff _ _ dist_nonneg]

@[fun_prop] theorem continuous_block : Continuous (block (X := X) (G := G)) := by
  let := Fintype.ofFinite X
  exact isometry_block.continuous

theorem block_diag (d : X → G → ℂˣ) :
    block (fun x => diag (d x)) = diag (fun i => d i.1 i.2) := by
  classical
  ext ⟨x,i⟩ ⟨y,j⟩
  simp [block_apply, diag_apply, ite_and]

theorem block_scalar (d : X → ℂˣ) :
    block (fun x => scalar G (d x)) = diag (fun i => d i.1) :=
  block_diag (fun x _ => d x)

theorem block_perm (σ : X → G ≃ G) :
    block (fun x => perm (σ x)) = perm (Equiv.prodCongrRight σ) := by
  classical
  ext ⟨x,i⟩ ⟨y,j⟩
  by_cases e : x = y <;> simp [block_apply, perm_apply, e]

theorem reindex_block (e : X ≃ Y) (t : G ≃ H) :
    (block f).reindex (e.prodCongr t) =
      block (fun y => (f (e.symm y)).reindex t) := by
  classical
  ext; simp [block_apply]

theorem block_reindex (e : X → G ≃ H) :
    block (fun x => (f x).reindex (e x)) = (block f).reindex (Equiv.prodCongrRight e) := by
  classical
  ext ⟨x,i⟩ ⟨y,j⟩
  by_cases h : x = y <;> simp [block_apply, h]

theorem block_block (u : X → Y → MatU G) :
    block (fun x => block (u x)) =
      (block (fun i : X × Y => u i.1 i.2)).reindex (Equiv.prodAssoc ..) := by
  classical
  ext; simp [block_apply, ite_and]

theorem block_kron_block (u : Y → MatU H) :
    ((block f).kron (block u)).reindex (Equiv.prodProdProdComm ..) =
      block (fun i => (f i.1).kron (u i.2)) := by
  classical
  ext ⟨⟨x,y⟩,⟨i,j⟩⟩ ⟨⟨x',y'⟩,⟨i',j'⟩⟩
  simp [block_apply, ite_and]
  split_ifs <;> rfl

theorem block_kron (u : MatU H) :
    ((block f).kron u).reindex (Equiv.prodAssoc ..) =
      block (fun x => (f x).kron u) := by
  classical
  ext; simp [block_apply]

/-- A weak SVD (no positivity or ordering). -/
structure SVD (u : MatU G) where
  left : MatU G
  d : G → ℂˣ
  right : MatU G
  unitary_left : left.Unitary
  unitary_right : right.Unitary
  eq : u = left * diag d * right

instance (u : MatU G) : Nonempty (SVD u) := by
  classical
  let := Fintype.ofFinite G
  obtain ⟨s⟩ := u.mat.exists_rowSVD le_rfl
  have hp : 0 < u.mat.rdet := by rw [Matrix.rdet_square]; exact norm_pos_iff.mpr u.det_mat_ne_zero
  refine ⟨⟨ofIso s.U s.iso, fun i => Units.mk0 _ (Complex.ofReal_ne_zero.mpr (s.pos hp i).ne'),
    ofIso s.V (mul_eq_one_comm.mp s.coiso), .ofIso .., .ofIso .., MatU.ext ?_⟩⟩
  rw [mat_mul, mat_mul, mat_diag]
  exact s.eqn.symm

def svd (u : MatU G) : SVD u := Classical.ofNonempty

namespace SVD
variable {u : MatU G} (s : SVD u)

theorem bound_iff (a : ℝ) :
    u.Bound a ↔ ∀ i, |Real.log ‖(s.d i : ℂ)‖| ≤ a := by
  conv_lhs => rw [s.eq]
  rw [s.unitary_right.bound_mul_iff', s.unitary_left.bound_mul_iff, bound_diag]

theorem norm_det [Fintype G] : ‖u.det‖ = ∏ i, ‖(s.d i : ℂ)‖ := by
  conv_lhs => rw [s.eq]
  simp [det_diag, s.unitary_left.norm_det, s.unitary_right.norm_det]

theorem log_norm_det [Fintype G] :
    Real.log ‖u.det‖ = ∑ i, Real.log ‖(s.d i : ℂ)‖ := by
  rw [s.norm_det, Real.log_prod]
  simp

@[expose] def ofUnitary (h : u.Unitary) : SVD u :=
  ⟨u, fun _ => 1, 1, h, .one, by simp⟩

@[expose] def ofDiag (d : G → ℂˣ) : SVD (diag d) :=
  ⟨1, d, 1, .one, .one, by simp⟩

@[expose] def ofBlock {f : X → MatU G} (s : ∀ i, SVD (f i)) : SVD (block f) where
  left := block (fun i => (s i).left)
  d i := (s i.1).d i.2
  right := block (fun i => (s i).right)
  unitary_left := .block (fun i => (s i).unitary_left)
  unitary_right := .block (fun i => (s i).unitary_right)
  eq := by
    rw [← block_diag (fun i => (s i).d), ← block_mul, ← block_mul]
    exact congrArg block (funext fun i => (s i).eq)

end SVD

theorem Bound.log_norm_det {u : MatU G} {a : ℝ} (h : u.Bound a) :
    |Real.log ‖u.det‖| ≤ Nat.card G * a := by
  let := Fintype.ofFinite G
  rw [u.svd.log_norm_det]
  refine (Finset.abs_sum_le_sum_abs ..).trans ?_
  simpa [Nat.card_eq_fintype_card] using
    Finset.sum_le_sum (s := Finset.univ) (fun i _ => (u.svd.bound_iff a).mp h i)

theorem Unitary.of_bound {u : MatU G} (h : u.Bound 0) : u.Unitary := by
  let s := u.svd
  rw [s.eq]
  refine (s.unitary_left.mul (.diag fun i => ?_)).mul s.unitary_right
  rw [← Real.exp_log (norm_pos_iff.mpr (s.d i).ne_zero),
    abs_nonpos_iff.mp ((s.bound_iff _).mp h i), Real.exp_zero]

theorem bound_zero {u : MatU G} : u.Bound 0 ↔ u.Unitary := ⟨Unitary.of_bound, Unitary.bound⟩

end OAI.NumberTheory.BirchSwinnertonDyer.BSD.Ad.MatU
