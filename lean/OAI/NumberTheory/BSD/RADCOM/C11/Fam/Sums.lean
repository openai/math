module
public import OAI.NumberTheory.BSD.RADCOM.C11.Fam.Good
public import OAI.NumberTheory.BSD.RADCOM.C11.Fam.Eval
public import OAI.NumberTheory.BSD.RADCOM.EC.AG.Sigma
public import OAI.NumberTheory.BSD.RADCOM.Cat.Stack.Sigma
import OAI.NumberTheory.BSD.RADCOM.Cat.Stack.Matrix.Basic
import Mathlib.Algebra.Group.Pi.Units

/-!
# Sums and evaluation

With frames respected, evaluating sums agrees strictly with
stacking. This includes chart stability for a good family.
(Product of families instead concerns *tensor* structure.)
-/

public section
set_option autoImplicit false
noncomputable section

namespace OAI.NumberTheory.BSD.RADCOM
open Matrix (diagonal blockDiagonal')
open AG Sheet

section aux
variable {ι κ : Type} {R : Type*} [CommRing R] [Fintype ι] [DecidableEq ι]

private theorem inv_blockDiagonal {τ : ι → Type} [∀ i, Fintype (τ i)] [∀ i, DecidableEq (τ i)]
    {e : ∀ i, Matrix (τ i) (τ i) R} (h : ∀ i, IsUnit (e i)) :
    (blockDiagonal' e)⁻¹ = blockDiagonal' (fun i => (e i)⁻¹) := by
  apply Matrix.inv_eq_right_inv
  simp only [← Matrix.blockDiagonal'_mul, Mat.mul_inv (h _)]
  exact Matrix.blockDiagonal'_one

private theorem inv_diagonal {e : ι → R} (h : ∀ i, IsUnit (e i)) :
    (diagonal e)⁻¹ = diagonal (fun i => Ring.inverse (e i)) := by
  apply Matrix.inv_eq_right_inv
  simp only [Matrix.diagonal_mul_diagonal, Ring.mul_inverse_cancel _ (h _), Matrix.diagonal_one]

private theorem inv_line {e : R} (h : IsUnit e) :
    (Matrix.of (m := Unit) (n := Unit) (fun _ _ => e))⁻¹ = Matrix.of fun _ _ => Ring.inverse e := by
  apply Matrix.inv_eq_right_inv
  ext
  simp [Matrix.mul_apply, Ring.mul_inverse_cancel _ h]

end aux

namespace C11

variable {k : Type} [Field k] {X : Space k}
variable {ι κ : Type} [Fintype ι] [Fintype κ] [DecidableEq ι]
variable {τ : ι → Type} [∀ i, Fintype (τ i)] [∀ i, DecidableEq (τ i)]

namespace Spot
variable (P : Spot X)

theorem frame_sigma {U : ∀ i, Bundle X (τ i)} {e : ∀ i, Matrix (τ i) (τ i) P.aff.Fn}
    (h : ∀ i, P.Frame (U i) (e i)) :
    P.Frame (.sigma U) (blockDiagonal' e) :=
  Bundle.Frame.sigma h

theorem frame_lines {L : ι → Line X} {e : ι → P.aff.Fn}
    (h : ∀ i, P.LFrame (L i) (e i)) :
    P.Frame (.lines L) (diagonal e) := by
  constructor
  · rw [Bundle.pull_lines, Bundle.mem_free_lines]
    intro i j
    rw [Matrix.diagonal_apply]
    split
    · exact (h i).mem
    · exact Submodule.zero_mem _
  · have u : IsUnit e := Pi.isUnit_iff.mpr (fun i => (h i).unit)
    exact u.map (Matrix.diagonalRingHom _ _)

end Spot

namespace Op
variable {C : Sheet} [C.Linear k] {W : C.Ob} (P : Op W X)

theorem srow_mat_sigma {e : ∀ i, Matrix (τ i) (τ i) P.aff.Fn}
    (h : ∀ i, IsUnit (e i)) (g : Matrix κ κ P.aff.Fn)
    (f : Matrix (Σ i, τ i) κ X.Fn) (i : ι) :
    Mat.srow (P.mat g (blockDiagonal' e) f) i = P.mat g (e i) (Mat.srow f i) := by
  rw [mat, mat, Spot.readMat, Spot.readMat, inv_blockDiagonal h]
  rw [Mat.srow_map, Mat.srow_map, Mat.srow_mul]
  rw [Mat.srow_block_mul, Mat.srow_map]

theorem row_mat_lines {e : ι → P.aff.Fn} (h : ∀ i, IsUnit (e i)) (g : Matrix κ κ P.aff.Fn)
    (f : Matrix ι κ X.Fn) (i : ι) :
    Mat.row (P.mat g (diagonal e) f) i = P.mat g (.of fun _ _ => e i) (Mat.row f i) := by
  rw [mat, mat, Spot.readMat, Spot.readMat, inv_diagonal h, inv_line (h i)]
  rw [Mat.row_map, Mat.row_map, Mat.row_mul]
  congr 3
  ext
  rw [Mat.row_apply, Matrix.diagonal_mul, Matrix.mul_apply]
  simp

omit [∀ i, DecidableEq (τ i)] in
theorem scol_mat_sigma [DecidableEq κ] (e : ∀ i, Matrix (τ i) (τ i) P.aff.Fn)
    (g : Matrix κ κ P.aff.Fn) (f : Matrix κ (Σ i, τ i) X.Fn) (i : ι) :
    Mat.scol (P.mat (blockDiagonal' e) g f) i = P.mat (e i) g (Mat.scol f i) := by
  rw [mat, mat, Spot.readMat, Spot.readMat, Mat.scol_map, Mat.scol_map, Mat.scol_mul_block,
    Mat.scol_mul, Mat.scol_map]

theorem col_mat_lines [DecidableEq κ] (e : ι → P.aff.Fn)
    (g : Matrix κ κ P.aff.Fn) (f : Matrix κ ι X.Fn) (i : ι) :
    Mat.col (P.mat (diagonal e) g f) i = P.mat (.of fun _ _ => e i) g (Mat.col f i) := by
  rw [mat, mat, Spot.readMat, Spot.readMat, Matrix.mul_assoc, Matrix.mul_assoc, Mat.col_map,
    Mat.col_map, Mat.col_mul]
  congr 3
  ext
  rw [Mat.col_apply, Matrix.mul_diagonal, Matrix.mul_apply]
  simp

variable {s : C.Stack ι} {t : C.Stack κ}

theorem pr_arr_lines (hs : ∀ i, s.part i = W) (ht : ∀ j, t.part j = W)
    {e : ι → P.aff.Fn} (h : ∀ i, IsUnit (e i)) (g : Matrix κ κ P.aff.Fn)
    (f : Matrix ι κ X.Fn) (i : ι) :
    s.pr i ⊚ P.arr t s g (diagonal e) f =
    P.arr t (.single W) g (.of fun _ _ => e i) (Mat.row f i) := by
  rw [arr, arr, ← P.row_mat_lines h]
  apply (Stack.eq_opMat_iff _ _ ht (fun _ => rfl) _ ⟨rfl,by simp [hs]⟩).mpr
  intro _ j
  simp [hs]
  exact t.pr_opMat_inc s ht hs _ i j

theorem arr_inc_lines [DecidableEq κ]
    (hs : ∀ i, s.part i = W) (ht : ∀ j, t.part j = W)
    (e : ι → P.aff.Fn) (g : Matrix κ κ P.aff.Fn) (f : Matrix κ ι X.Fn) (i : ι) :
    P.arr s t (diagonal e) g f ⊚ s.inc i =
    P.arr (.single W) t (.of fun _ _ => e i) g (Mat.col f i) := by
  rw [arr, arr, ← P.col_mat_lines]
  apply (Stack.eq_opMat_iff _ _ (fun _ => rfl) ht _ ⟨by simp [hs],rfl⟩).mpr
  intro j _
  simp [hs]
  exact s.pr_opMat_inc t hs ht _ j i

namespace Good
variable [C.Ab] {S : Shell C} {c : Chart S ℝ} {q : S.Shapes} {F : S.F}
variable {P}

/-- Stability in a sum of lines. -/
theorem stable_lines (h : P.Good c q F) (hs : ∀ i, s.part i = W)
    {L : ι → Line X} {e : ι → P.aff.Fn} (he : ∀ i, P.LFrame (L i) (e i)) :
    c.Stable s (fun i => P.objL q F (L i) (e i))
      (P.obj q F s (.lines L) (diagonal e)) where
  ok := h.ok_obj hs (P.frame_lines he)
  total := h.eta_obj.symm
  inc i := by
    have p := P.arr_inc_lines hs hs e (diagonal e) 1 i
    rw [P.arr_one hs (P.frame_lines he)] at p
    simp at p
    rw [p]
    exact h.integral (fun _ => rfl) hs (he i).bundle (P.frame_lines he)
      (Bundle.mem_lines_left.mp (Bundle.lines L).one_mem i)
  pr i := by
    have p := P.pr_arr_lines hs hs (fun j => (he j).unit) (diagonal e) 1 i
    rw [P.arr_one hs (P.frame_lines he)] at p
    simp at p
    rw [p]
    exact h.integral hs (fun _ => rfl) (P.frame_lines he) (he i).bundle
      (Bundle.mem_lines_right.mp (Bundle.lines L).one_mem i)

end Good

variable {r : ∀ i, C.Stack (τ i)}

theorem pr_arr_sigma (hs : ∀ i, s.part i = (r i).total) (hr : ∀ i j, (r i).part j = W)
    (ht : ∀ j, t.part j = W) {e : ∀ i, Matrix (τ i) (τ i) P.aff.Fn}
    (h : ∀ i, IsUnit (e i)) (g : Matrix κ κ P.aff.Fn)
    (f : Matrix (Σ i, τ i) κ X.Fn) (i : ι) :
    s.pr i ⊚ P.arr t (s.sigma r hs) g (blockDiagonal' e) f =
    P.arr t (r i) g (e i) (Mat.srow f i) := by
  rw [arr, arr, ← P.srow_mat_sigma h]
  apply (Stack.eq_opMat_iff _ _ ht (hr _) _ ⟨rfl,by simp [hs]⟩).mpr
  intro j l
  rw [Arr.comp_assoc, ← Arr.comp_assoc]
  exact t.pr_opMat_inc (s.sigma r hs) ht (fun _ => hr _ _) _ ⟨i,j⟩ l

omit [∀ i, DecidableEq (τ i)] in
theorem arr_inc_sigma [DecidableEq κ]
    (hs : ∀ i, s.part i = (r i).total) (hr : ∀ i j, (r i).part j = W)
    (ht : ∀ j, t.part j = W) (e : ∀ i, Matrix (τ i) (τ i) P.aff.Fn) (g : Matrix κ κ P.aff.Fn)
    (f : Matrix κ (Σ i, τ i) X.Fn) (i : ι) :
    P.arr (s.sigma r hs) t (blockDiagonal' e) g f ⊚ s.inc i =
    P.arr (r i) t (e i) g (Mat.scol f i) := by
  rw [arr, arr, ← P.scol_mat_sigma]
  apply (Stack.eq_opMat_iff _ _ (hr _) ht _ ⟨by simp [hs],rfl⟩).mpr
  intro l j
  rw [Arr.comp_assoc]
  exact (s.sigma r hs).pr_opMat_inc t (fun _ => hr _ _) ht _ l ⟨i,j⟩

variable [C.Ab] {S : Shell C} {c : Chart S ℝ} {q : S.Shapes} {F : S.F}
variable {P}

/-- Stability in an arbitrary sum. -/
theorem Good.stable_sigma (h : P.Good c q F)
    (hs : ∀ i, s.part i = (r i).total) (hr : ∀ i j, (r i).part j = W)
    {U : ∀ i, Bundle X (τ i)} {e : ∀ i, Matrix (τ i) (τ i) P.aff.Fn}
    (he : ∀ i, P.Frame (U i) (e i)) :
    c.Stable s (fun i => P.obj q F (r i) (U i) (e i))
      (P.obj q F (s.sigma r hs) (.sigma U) (blockDiagonal' e)) where
  ok := h.ok_obj (fun _ => hr _ _) (P.frame_sigma he)
  total := (h.eta_obj (s := s.sigma r hs)).symm
  inc i := by
    have p := P.arr_inc_sigma hs hr (t := s.sigma r hs)
      (fun _ => hr _ _) e (blockDiagonal' e) 1 i
    rw [P.arr_one (s := s.sigma r hs) (fun _ => hr _ _) (P.frame_sigma he)] at p
    simp at p
    rw [p]
    exact h.integral (hr _) (fun _ => hr _ _) (he i) (P.frame_sigma he)
      (Bundle.scol_one_mem U i)
  pr i := by
    have p := P.pr_arr_sigma hs hr (t := s.sigma r hs)
      (fun _ => hr _ _) (fun j => (he j).unit) (blockDiagonal' e) 1 i
    rw [P.arr_one (s := s.sigma r hs) (fun _ => hr _ _) (P.frame_sigma he)] at p
    simp at p
    rw [p]
    exact h.integral (fun _ => hr _ _) (hr _) (P.frame_sigma he) (he i)
      (Bundle.srow_one_mem U i)

end Op
end C11
end OAI.NumberTheory.BSD.RADCOM
