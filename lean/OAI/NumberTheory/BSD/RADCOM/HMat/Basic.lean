module
public import OAI.NumberTheory.BSD.RADCOM.HMat.Analysis

/-!
# Basic Hermitian matrix algebra

Congruence, positivity, rank-one forms.
-/

@[expose] public noncomputable section

namespace OAI.NumberTheory.BSD.RADCOM
open scoped Quaternion

open scoped RealInnerProductSpace

variable {ι κ γ : Type}

namespace HMat

/-! ### Linear operations -/

section

def trLinear : HMat ι →ₗ[ℝ] ℝ := QMat.trLinear.comp matLinear

@[simp] theorem trLinear_apply (A : HMat ι) :
    trLinear A = tr A := rfl

@[simp] theorem tr_zero :
    tr (0 : HMat ι) = 0 := map_zero trLinear

@[simp] theorem tr_add (A B : HMat ι) :
    tr (A+B) = tr A + tr B := map_add trLinear A B

@[simp] theorem tr_neg (A : HMat ι) :
    tr (-A) = -tr A := map_neg trLinear A

@[simp] theorem tr_sub (A B : HMat ι) :
    tr (A-B) = tr A - tr B := map_sub trLinear A B

@[simp] theorem tr_smul (t : ℝ) (A : HMat ι) :
    tr (t • A) = t * tr A := map_smul trLinear t A

theorem tr_sum {α : Type*} (s : Finset α) (a : α → HMat ι) :
    tr (∑ i ∈ s, a i) = ∑ i ∈ s, tr (a i) := map_sum trLinear _ _

end

section
variable (i : ι)

def diagonalL : HMat ι →L[ℝ] ℝ where
  toFun A := A.diagonal i
  map_add' _ _ := by simp [diagonal]
  map_smul' _ _ := by simp [diagonal]
  cont := continuous_diagonal i

@[simp] theorem diagonalL_apply (A : HMat ι) :
    diagonalL i A = diagonal A i := rfl

@[simp] theorem diagonal_zero :
    diagonal (0 : HMat ι) i = 0 := map_zero (diagonalL i)

@[simp] theorem diagonal_add (A B : HMat ι) :
    diagonal (A+B) i = diagonal A i + diagonal B i := map_add (diagonalL i) A B

@[simp] theorem diagonal_neg (A : HMat ι) :
    diagonal (-A) i = -diagonal A i := map_neg (diagonalL i) A

@[simp] theorem diagonal_sub (A B : HMat ι) :
    diagonal (A-B) i = diagonal A i - diagonal B i := map_sub (diagonalL i) A B

@[simp] theorem diagonal_smul (t : ℝ) (A : HMat ι) :
    diagonal (t • A) i = t * diagonal A i := map_smul (diagonalL i) t A

theorem diagonal_sum {α : Type*} (s : Finset α) (a : α → HMat ι) :
    diagonal (∑ j ∈ s, a j) i = ∑ j ∈ s, diagonal (a j) i := map_sum (diagonalL i) _ _

end

section
variable (M : QMat ι κ)

def pullL : HMat ι →L[ℝ] HMat κ where
  toFun A := A.pull M
  map_add' _ _ := ext (by simp only [mat_pull, mat_add, QMat.mul_add, QMat.add_mul])
  map_smul' _ _ := ext (by simp)
  cont := by fun_prop

@[simp] theorem pullL_apply (A : HMat ι) :
    pullL M A = pull A M := rfl

@[simp] theorem zero_pull :
    pull (0 : HMat ι) M = 0 := map_zero (pullL M)

@[simp] theorem add_pull (A B : HMat ι) :
    pull (A+B) M = pull A M + pull B M := map_add (pullL M) A B

@[simp] theorem neg_pull (A : HMat ι) :
    pull (-A) M = -pull A M := map_neg (pullL M) A

@[simp] theorem sub_pull (A B : HMat ι) :
    pull (A-B) M = pull A M - pull B M := map_sub (pullL M) A B

@[simp] theorem smul_pull (t : ℝ) (A : HMat ι) :
    pull (t • A) M = t • pull A M := map_smul (pullL M) t A

theorem sum_pull {α : Type*} (s : Finset α) (a : α → HMat ι) :
    pull (∑ i ∈ s, a i) M = ∑ i ∈ s, pull (a i) M := map_sum (pullL M) _ _

end

section
variable (M : QMat κ ι)

def pushL : HMat ι →L[ℝ] HMat κ where
  toFun A := A.push M
  map_add' _ _ := ext (by simp only [mat_push, mat_add, QMat.mul_add, QMat.add_mul])
  map_smul' _ _ := ext (by simp)
  cont := by fun_prop

@[simp] theorem pushL_apply (A : HMat ι) :
    pushL M A = push A M := rfl

@[simp] theorem zero_push :
    push (0 : HMat ι) M = 0 := map_zero (pushL M)

@[simp] theorem add_push (A B : HMat ι) :
    push (A+B) M = push A M + push B M := map_add (pushL M) A B

@[simp] theorem neg_push (A : HMat ι) :
    push (-A) M = -push A M := map_neg (pushL M) A

@[simp] theorem sub_push (A B : HMat ι) :
    push (A-B) M = push A M - push B M := map_sub (pushL M) A B

@[simp] theorem smul_push (t : ℝ) (A : HMat ι) :
    push (t • A) M = t • push A M := map_smul (pushL M) t A

theorem sum_push {α : Type*} (s : Finset α) (a : α → HMat ι) :
    push (∑ i ∈ s, a i) M = ∑ i ∈ s, push (a i) M := map_sum (pushL M) _ _

end

section
variable [Finite κ] (f : κ → ι)

def selectL : HMat ι →L[ℝ] HMat κ := pushL (QMat.select f)

@[simp] theorem selectL_apply (A : HMat ι) :
    selectL f A = select A f := rfl

@[simp] theorem zero_select :
    select (0 : HMat ι) f = 0 := map_zero (selectL f)

@[simp] theorem add_select (A B : HMat ι) :
    select (A+B) f = select A f + select B f := map_add (selectL f) A B

@[simp] theorem neg_select (A : HMat ι) :
    select (-A) f = -select A f := map_neg (selectL f) A

@[simp] theorem sub_select (A B : HMat ι) :
    select (A-B) f = select A f - select B f := map_sub (selectL f) A B

@[simp] theorem smul_select (t : ℝ) (A : HMat ι) :
    select (t • A) f = t • select A f := map_smul (selectL f) t A

theorem sum_select {α : Type*} (s : Finset α) (a : α → HMat ι) :
    select (∑ i ∈ s, a i) f = ∑ i ∈ s, select (a i) f := map_sum (selectL f) _ _

end

/-! ### Congruence -/

@[simp] theorem pull_adj (A : HMat ι) (M : QMat κ ι) :
    A.pull M.adj = A.push M := ext (by simp)

@[simp] theorem push_adj (A : HMat ι) (M : QMat ι κ) :
    A.push M.adj = A.pull M := ext (by simp)

@[simp] theorem pull_zero (A : HMat ι) : A.pull (0 : QMat ι κ) = 0 := ext (by simp)

@[simp] theorem push_zero (A : HMat ι) : A.push (0 : QMat κ ι) = 0 := ext (by simp)

@[simp] theorem pull_one [Finite ι] (A : HMat ι) :
    A.pull (1 : QMat ι ι) = A := ext (by simp)

@[simp] theorem push_one [Finite ι] (A : HMat ι) :
    A.push (1 : QMat ι ι) = A := ext (by simp)

theorem pull_mul (A : HMat ι) (M : QMat ι κ) (N : QMat κ γ) :
    A.pull (M * N) = (A.pull M).pull N :=
  ext (by simp [QMat.mul_assoc])

theorem push_mul (A : HMat ι) (M : QMat γ κ) (N : QMat κ ι) :
    A.push (M * N) = (A.push N).push M :=
  ext (by simp [QMat.mul_assoc])

@[simp] theorem pull_quad (A : HMat ι) (M : QMat ι κ) (x : QCol κ) :
    (A.pull M).quad x = A.quad (M * x) := by simp [quad, QMat.mul_assoc]

@[simp] theorem push_quad (A : HMat ι) (M : QMat κ ι) (x : QCol κ) :
    (A.push M).quad x = A.quad (M.adj * x) := by rw [← pull_adj, pull_quad]

theorem inner_pull (A : HMat ι) (M : QMat ι κ) (B : HMat κ) :
    ⟪A.pull M, B⟫ = ⟪A, B.push M⟫ := by
  rw [inner_eq_tr, inner_eq_tr, mat_pull, mat_push, QMat.mul_assoc, QMat.mul_assoc,
    QMat.tr_mul_comm]
  simp only [QMat.mul_assoc]

theorem select_apply (A : HMat ι) [Finite κ] (f : κ → ι) (i j) :
    A.select f i j = A (f i) (f j) := by simp

@[simp] theorem diagonal_select (A : HMat ι) [Finite κ] (f : κ → ι) (i) :
    (A.select f).diagonal i = A.diagonal (f i) := by simp [diagonal]

@[simp] theorem select_id (A : HMat ι) [Finite ι] : A.select id = A := ext (by simp)

theorem select_select (A : HMat ι) [Finite κ] [Finite γ] (f : κ → ι) (g : γ → κ) :
    (A.select f).select g = A.select (f ∘ g) :=
  ext_apply fun i j => by rw [select_apply, select_apply, select_apply]; rfl

theorem pull_mono (M : QMat ι κ) : Monotone (fun A => pull A M) := by
  intro A B h x
  rw [pull_quad, pull_quad]
  exact h _

theorem push_mono (M : QMat κ ι) : Monotone (fun A => push A M) := by
  intro A B h x
  rw [push_quad, push_quad]
  exact h _

theorem select_mono [Finite κ] (f : κ → ι) :
    Monotone (fun A => select A f) := push_mono _

variable {A B : HMat ι}

theorem pull_nonneg (h : 0 ≤ A) (M : QMat ι κ) : 0 ≤ A.pull M :=
  (zero_pull M).symm.le.trans (pull_mono M h)

theorem push_nonneg (h : 0 ≤ A) (M : QMat κ ι) : 0 ≤ A.push M :=
  (zero_push M).symm.le.trans (push_mono M h)

theorem select_nonneg (h : 0 ≤ A) [Finite κ] (f : κ → ι) : 0 ≤ A.select f :=
  push_nonneg h _

/-! ### Diagonal entries and trace -/

@[simp] theorem quad_unitCol (A : HMat ι) (i) :
    A.quad (QMat.unitCol i) = A.diagonal i := by
  rw [quad, QMat.tr_fintype]
  simp [diagonal]

theorem diagonal_mono (h : A ≤ B) (i) : A.diagonal i ≤ B.diagonal i := by
  simpa only [quad_unitCol] using h (QMat.unitCol i)

theorem diagonal_nonneg (h : 0 ≤ A) (i) : 0 ≤ A.diagonal i := by
  simpa using diagonal_mono h i

theorem tr_nonneg (h : 0 ≤ A) : 0 ≤ A.tr := by
  obtain ⟨s, hs⟩ := A.mat.exists_rows
  rw [tr, QMat.tr_of_rows hs]
  exact Finset.sum_nonneg fun i _ => diagonal_nonneg h i

theorem tr_mono (h : A ≤ B) : A.tr ≤ B.tr := by
  rw [← sub_nonneg, ← tr_sub]
  exact tr_nonneg (sub_nonneg.mpr h)

theorem tr_fintype [Fintype ι] (A : HMat ι) :
    A.tr = ∑ i, A.diagonal i := A.mat.tr_fintype

@[simp] theorem inner_one [Finite ι] (A : HMat ι) : ⟪A, 1⟫ = A.tr := by
  rw [inner_eq_tr, mat_one, QMat.mul_one]; rfl

@[simp] theorem tr_one [Finite ι] : (1 : HMat ι).tr = Nat.card ι := QMat.tr_one

theorem norm_one [Finite ι] : ‖(1 : HMat ι)‖ = √(Nat.card ι) := QMat.norm_one

@[simp] theorem diagonal_one [Finite ι] (i : ι) : (1 : HMat ι).diagonal i = 1 := by
  classical
  simp [diagonal, QMat.one_apply]

@[simp] theorem one_quad [Finite ι] (x : QCol ι) :
    (1 : HMat ι).quad x = ‖x‖ ^ 2 := by simp [quad]

theorem posDef_one [Finite ι] : (1 : HMat ι).PosDef := by
  intro x hx
  rw [one_quad]
  exact pow_pos (norm_pos_iff.mpr hx) _

instance [Finite ι] : ZeroLEOneClass (HMat ι) := ⟨posDef_one.nonneg⟩

theorem PosDef.of_le (h : A.PosDef) (h' : A ≤ B) : B.PosDef :=
  fun _ hx => lt_of_lt_of_le (h hx) (h' _)

theorem PosDef.smul (h : A.PosDef) {t : ℝ} (ht : 0 < t) : (t • A).PosDef := by
  intro x hx
  rw [smul_quad]
  exact mul_pos ht (h hx)

end HMat

/-! ### Gram forms -/

namespace QMat

@[simp] theorem sq_zero : (0 : QMat ι κ).sq = 0 := HMat.ext (by simp)
@[simp] theorem cov_zero : (0 : QMat ι κ).cov = 0 := HMat.ext (by simp)

@[simp] theorem sq_adj (M : QMat ι κ) : M.adj.sq = M.cov := HMat.ext (by simp)
@[simp] theorem cov_adj (M : QMat ι κ) : M.adj.cov = M.sq := HMat.ext (by simp)

@[simp] theorem sq_neg (M : QMat ι κ) : (-M).sq = M.sq := HMat.ext (by simp)
@[simp] theorem cov_neg (M : QMat ι κ) : (-M).cov = M.cov := HMat.ext (by simp)

@[simp] theorem sq_smul (t : ℝ) (M : QMat ι κ) :
    (t • M).sq = t^2 • M.sq := HMat.ext (by simp [pow_two, smul_smul])

@[simp] theorem cov_smul (t : ℝ) (M : QMat ι κ) :
    (t • M).cov = t^2 • M.cov := HMat.ext (by simp [pow_two, smul_smul])

@[simp] theorem sq_quad (M : QMat ι κ) (x) : M.sq.quad x = ‖M * x‖ ^ 2 := by
  rw [HMat.quad, HMat.mat_sq, ← tr_adj_mul_self]
  simp [mul_assoc]

@[simp] theorem cov_quad (M : QMat ι κ) (x) :
    M.cov.quad x = ‖M.adj * x‖ ^ 2 := by rw [← sq_adj, sq_quad]

theorem sq_nonneg (M : QMat ι κ) : 0 ≤ M.sq := by
  rw [HMat.nonneg_iff]
  intro x
  rw [sq_quad]
  positivity

theorem cov_nonneg (M : QMat ι κ) : 0 ≤ M.cov := by
  rw [← sq_adj]
  exact sq_nonneg _

theorem sq_mul (M : QMat ι κ) (N : QMat κ γ) : (M * N).sq = M.sq.pull N :=
  HMat.ext (by simp [mul_assoc])

theorem cov_mul (M : QMat ι κ) (N : QMat κ γ) : (M * N).cov = N.cov.push M :=
  HMat.ext (by simp [mul_assoc])

@[simp] theorem sq_eq_zero (M : QMat ι κ) : M.sq = 0 ↔ M = 0 := by
  rw [← HMat.mat_inj, HMat.mat_sq, HMat.mat_zero, adj_mul_self_eq_zero]

@[simp] theorem cov_eq_zero (M : QMat ι κ) : M.cov = 0 ↔ M = 0 := by
  rw [← HMat.mat_inj, HMat.mat_cov, HMat.mat_zero, mul_self_adj_eq_zero]

end QMat

namespace HMat

@[simp] theorem tr_sq (M : QMat ι κ) : M.sq.tr = ‖M‖ ^ 2 := by simp [tr]
@[simp] theorem tr_cov (M : QMat ι κ) : M.cov.tr = ‖M‖ ^ 2 := by simp [tr]

theorem inner_cov (A : HMat ι) (x : QCol ι) : ⟪A, x.cov⟫ = A.quad x := by
  rw [inner_eq_tr, mat_cov, quad, ← QMat.mul_assoc, QMat.tr_mul_comm, QMat.mul_assoc]

@[simp] theorem norm_cov (x : QCol ι) : ‖x.cov‖ = ‖x‖ ^ 2 := by
  rw [← norm_mat, mat_cov, QMat.norm_col_mul_row, QMat.norm_adj, pow_two]

@[simp] theorem norm_sq (x : QRow ι) : ‖x.sq‖ = ‖x‖ ^ 2 := by
  rw [← QMat.cov_adj, norm_cov, QMat.norm_adj]

theorem abs_quad_le (A : HMat ι) (x) :
    |A.quad x| ≤ ‖A‖ * ‖x‖ ^ 2 := by
  rw [← inner_cov, ← norm_cov]
  exact abs_real_inner_le_norm _ _

theorem le_norm_smul_one [Finite ι] (A : HMat ι) : A ≤ ‖A‖ • (1 : HMat ι) := by
  intro x
  rw [smul_quad, one_quad]
  exact (le_abs_self _).trans (abs_quad_le ..)

theorem le_add_norm [Finite ι] (A B : HMat ι) : A ≤ B + ‖A-B‖ • (1 : HMat ι) := by
  rw [add_comm, ← sub_le_iff_le_add]
  exact le_norm_smul_one _

theorem one_pull [Finite ι] (M : QMat ι κ) :
    (1 : HMat ι).pull M = M.sq := ext (by simp)

theorem one_push [Finite ι] (M : QMat κ ι) :
    (1 : HMat ι).push M = M.cov := ext (by simp)

/-! ### Scalars -/

theorem scalar_eq_smul (x : ℝ) : scalar x = x • (1 : HMat Unit) :=
  ext (by simp)

section

def scalarL : ℝ →L[ℝ] HMat Unit where
  toFun := scalar
  map_add' _ _ := by simp only [scalar_eq_smul, add_smul]
  map_smul' _ _ := by simp [scalar_eq_smul, mul_smul]
  cont := continuous_scalar

@[simp] theorem scalarL_apply (A : ℝ) :
    scalarL A = scalar A := rfl

@[simp] theorem scalar_zero :
    scalar (0 : ℝ) = 0 := map_zero scalarL

@[simp] theorem scalar_add (A B : ℝ) :
    scalar (A+B) = scalar A + scalar B := map_add scalarL A B

@[simp] theorem scalar_neg (A : ℝ) :
    scalar (-A) = -scalar A := map_neg scalarL A

@[simp] theorem scalar_sub (A B : ℝ) :
    scalar (A-B) = scalar A - scalar B := map_sub scalarL A B

theorem scalar_mul (t A : ℝ) :
    scalar (t * A) = t • scalar A := map_smul scalarL t A

theorem scalar_sum {α : Type*} (s : Finset α) (a : α → ℝ) :
    scalar (∑ i ∈ s, a i) = ∑ i ∈ s, scalar (a i) := map_sum scalarL _ _

end

@[simp] theorem scalar_one : scalar 1 = 1 := by rw [scalar_eq_smul, one_smul]

@[simp] theorem diagonal_scalar (x : ℝ) (i) : (scalar x).diagonal i = x := rfl

@[simp] theorem tr_scalar (x : ℝ) : (scalar x).tr = x := by simp [tr_fintype]

@[simp] theorem scalar_diagonal (A : HMat Unit) (i) :
    scalar (A.diagonal i) = A :=
  ext_apply fun _ _ => A.coe_diagonal i

@[simp] theorem scalar_tr (A : HMat Unit) : scalar A.tr = A := by
  simp [tr_fintype]

theorem pull_col (A : HMat ι) (x : QCol ι) : A.pull x = scalar (A.quad x) :=
  (scalar_tr _).symm

@[simp] theorem scalar_le {x y : ℝ} : scalar x ≤ scalar y ↔ x ≤ y := by
  constructor
  · intro h
    simpa using diagonal_mono h ()
  · intro h
    rw [scalar_eq_smul, scalar_eq_smul]
    exact smul_le_smul_of_nonneg_right h zero_le_one

@[simp] theorem scalar_nonneg {x : ℝ} : 0 ≤ scalar x ↔ 0 ≤ x := by
  rw [← scalar_zero, scalar_le]

theorem PosDef.diagonal_pos {A : HMat ι} (h : A.PosDef) (i) :
    0 < A.diagonal i := by
  rw [← quad_unitCol]
  exact h (norm_ne_zero_iff.mp (by simp))

@[simp] theorem posDef_scalar {x : ℝ} : (scalar x).PosDef ↔ 0 < x := by
  constructor
  · intro h
    simpa using h.diagonal_pos ()
  · intro h
    rw [scalar_eq_smul]
    exact posDef_one.smul h

theorem scalar_pull (x : ℝ) (M : QRow ι) :
    (scalar x).pull M = x • M.sq := by rw [scalar_eq_smul, smul_pull, one_pull]

theorem scalar_push (x : ℝ) (M : QCol ι) :
    (scalar x).push M = x • M.cov := by rw [scalar_eq_smul, smul_push, one_push]

end HMat
end OAI.NumberTheory.BSD.RADCOM
