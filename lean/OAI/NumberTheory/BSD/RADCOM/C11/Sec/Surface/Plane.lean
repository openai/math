module

public import OAI.NumberTheory.BSD.RADCOM.C11.Sec.Atlas

@[expose] public section
noncomputable section
namespace OAI.NumberTheory.BSD.RADCOM.C11

structure SitePlane (I J : Type) where
  x : I → ℤ
  y : I → ℤ
  k : ℤ
  r : J → ℤ

namespace SitePlane
open C11EC
open scoped Matrix

variable {I J Λ : Type}

/-- Probe columns -/
def columns (x y : I → ℤ) : Matrix I (Fin 2) ℤ := Matrix.of fun i ↦ ![x i, y i]

def diag (k : ℤ) : BMat := Matrix.diagonal fun _ ↦ k

lemma qval_diag (k : ℤ) (w : BVec) :
    qval (diag k) w = k * ((w 0)^2 + (w 1)^2) := by
  simp [diag, qval, Matrix.mulVec, dotProduct, Fin.sum_univ_two]
  ring

section core
variable [Fintype I] (A : Atlas I Λ) (x y : I → ℤ) (k : ℤ) (i : Λ)

/-- Intrinsic cost -/
def inner : BMat := (columns x y)ᵀ * A.T i * columns x y

/-- Total cost without graphs -/
def core : BMat := diag k + inner A x y i

lemma symm_inner : (inner A x y i).IsSymm := isSymm_congr (A.symm i) _

lemma symm_core : (core A x y k i).IsSymm :=
  (Matrix.isSymm_diagonal _).add (symm_inner ..)

lemma qval_inner (w : BVec) :
    qval (inner A x y i) w = A.width i (columns x y *ᵥ w) :=
  qval_congr ..

lemma inner_app (j k : Fin 2) :
    inner A x y i j k =
      (![x,y] j) ⬝ᵥ A.T i *ᵥ (![x,y] k) := by
  rw [inner, Matrix.mul_assoc]
  fin_cases j <;> fin_cases k <;> rfl

lemma inner_x : inner A x y i 0 0 = A.width i x := inner_app ..

lemma inner_y : inner A x y i 1 1 = A.width i y := inner_app ..

lemma core_nsmul (m : ℕ) :
    core A (m • x) (m • y) ((m : ℤ)^2 * k) i = ((m : ℤ)^2) • core A x y k i := by
  have eq : columns (m • x) (m • y) = (m : ℤ) • columns x y := by
    rw [natCast_zsmul]
    ext j a
    fin_cases a <;> rfl
  rw [core, core, inner, inner, eq, Matrix.transpose_smul,
    Matrix.mul_smul, Matrix.smul_mul, Matrix.smul_mul, smul_smul, ← pow_two, smul_add]
  congr 1
  ext i j
  simp [diag, Matrix.diagonal_apply]

end core

def hor : BVec := ![1,0]

def ver : BVec := ![0,1]

variable (p : SitePlane I J)

/-- Surface probe map -/
def matrix : Matrix I (Fin 2) ℤ := columns p.x p.y

/-- Direction of a graph -/
def dir (j : J) : BVec := ![p.r j, 1]

lemma dir_ne (j) : p.dir j ≠ 0 :=
  fun h ↦ one_ne_zero (congrFun h 1)

def slope (j : J) : I → ℤ := p.y + p.r j • p.x

lemma matrix_hor : p.matrix *ᵥ hor = p.x := by
  ext i
  simp [matrix, columns, hor, Matrix.mulVec, dotProduct, Fin.sum_univ_two]

lemma matrix_ver : p.matrix *ᵥ ver = p.y := by
  ext i
  simp [matrix, columns, ver, Matrix.mulVec, dotProduct, Fin.sum_univ_two]

lemma matrix_dir (j) : p.matrix *ᵥ p.dir j = p.slope j := by
  ext i
  simp [matrix, columns, dir, Matrix.mulVec, dotProduct, Fin.sum_univ_two, slope]
  ring

/-- Number of crossings between different graphs -/
def cross (j l : J) : ℤ := (p.r j - p.r l)^2

@[simp] lemma cross_self (j) : p.cross j j = 0 := by simp [cross]

lemma cross_comm (j l) : p.cross j l = p.cross l j := by unfold cross; ring

/-- Partial graph charge -/
def graph (s : Finset J) : BMat := ∑ j ∈ s, outer (perp (p.dir j))

lemma graph_symm (s) : (p.graph s).IsSymm := by
  rw [graph, Matrix.IsSymm, Matrix.transpose_sum]
  exact Finset.sum_congr rfl fun _ _ ↦ outer_symm _

lemma graph_qval (s) (w) :
    qval (p.graph s) w = ∑ j ∈ s, (w 0 - p.r j * w 1)^2 := by
  rw [graph, sum_qval]
  refine Finset.sum_congr rfl fun j _ ↦ ?_
  simp [qval_outer, dotProduct, Fin.sum_univ_two, dir]
  ring

lemma graph_dir (s) (j) :
    qval (p.graph s) (p.dir j) = ∑ l ∈ s, p.cross j l := by
  simp [graph_qval, dir, cross]

variable [Fintype J]

/-- Twist cost -/
def fee : BMat := diag p.k + p.graph Finset.univ

lemma fee_symm : p.fee.IsSymm := (Matrix.isSymm_diagonal _).add (p.graph_symm _)

lemma fee_hor : qval p.fee hor = p.k + Fintype.card J := by
  simp [fee, add_qval, qval_diag, graph_qval, hor]

lemma fee_ver : qval p.fee ver = p.k + ∑ j, (p.r j)^2 := by
  simp [fee, add_qval, qval_diag, graph_qval, ver]

lemma fee_dir (j) :
    qval p.fee (p.dir j) = p.k * ((p.r j)^2 + 1) + ∑ l, p.cross j l := by
  rw [fee, add_qval, graph_dir, qval_diag]
  simp [dir]

variable [Fintype I] (A : Atlas I Λ)

def total (i : Λ) : BMat := p.fee + inner A p.x p.y i

lemma total_qval (i) (w) :
    qval (p.total A i) w = qval p.fee w + A.width i (p.matrix *ᵥ w) := by
  rw [total, add_qval, qval_inner]
  rfl

lemma total_symm (i) : (p.total A i).IsSymm := p.fee_symm.add (symm_inner ..)

lemma total_hor (i) :
    p.total A i 0 0 = p.k + Fintype.card J + A.width i p.x := by
  have h := p.total_qval A i hor
  rw [matrix_hor, fee_hor, show hor = Pi.single 0 1 by ext k; fin_cases k <;> rfl,
    qval_single] at h
  exact h

lemma total_ver (i) :
    p.total A i 1 1 = p.k + (∑ j, (p.r j)^2) + A.width i p.y := by
  have h := p.total_qval A i ver
  rw [matrix_ver, fee_ver, show ver = Pi.single 1 1 by ext k; fin_cases k <;> rfl,
    qval_single] at h
  exact h

def rem (s : Finset J) (i : Λ) : BMat := p.total A i - p.graph s

lemma rem_empty (i) : p.rem A ∅ i = p.total A i := by simp [rem, graph]

lemma rem_univ (i) : p.rem A Finset.univ i = core A p.x p.y p.k i := by
  rw [rem, total, fee, core]
  abel

lemma rem_det [DecidableEq J] {j} {s : Finset J} (h : j ∉ s) (i) :
    (p.rem A (insert j s) i).det = (p.rem A s i).det - qval (p.rem A s i) (p.dir j) := by
  rw [← det_sub_outer_perp, rem, rem, graph, graph, Finset.sum_insert h, sub_add_eq_sub_sub_swap]

lemma rem_dir (s) (i) (j) :
    qval (p.rem A s i) (p.dir j) =
      qval p.fee (p.dir j) - (∑ l ∈ s, p.cross j l) + A.width i (p.slope j) := by
  rw [rem, sub_qval, total_qval, matrix_dir, graph_dir]
  abel

def Positive : Prop := ∀ i, BinPos (core A p.x p.y p.k i)

namespace Positive
variable {p A}

lemma rem (h : p.Positive A) (s : Finset J) (i) : BinPos (p.rem A s i) := by
  classical
  have eq : p.rem A s i = core A p.x p.y p.k i + p.graph (Finset.univ \ s) := by
    rw [← rem_univ, SitePlane.rem, SitePlane.rem, graph, graph, graph,
      Finset.sum_sdiff_eq_sub (Finset.subset_univ _)]
    abel
  rw [eq]
  refine (h i).add_psd (symm_core ..) (p.graph_symm _) fun w ↦ ?_
  rw [graph_qval]
  exact Finset.sum_nonneg fun _ _ ↦ sq_nonneg _

lemma total (h : p.Positive A) (i) : BinPos (p.total A i) := by
  rw [← rem_empty]
  exact h.rem ..

lemma rem_pos (h : p.Positive A) (s) (i) (j) :
    0 < qval (p.rem A s i) (p.dir j) :=
  (h.rem ..).qval_pos ((p.total_symm ..).sub (p.graph_symm _)) (p.dir_ne _)

end Positive
end SitePlane
end OAI.NumberTheory.BSD.RADCOM.C11
