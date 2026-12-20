module
public import OAI.NumberTheory.BSD.RADCOM.HMat.Positive

/-!
# Diagonal matrices

Algebra and positivity; also a constructor on finitely many axes.
-/

@[expose] public noncomputable section

namespace OAI.NumberTheory.BSD.RADCOM
open scoped Quaternion

variable {ι κ : Type}

section Finite
variable [Finite ι]

namespace QMat

@[simp] theorem diag_apply_same (d : ι → ℍ) (i) : diag d i i = d i := by
  classical
  simp [diag_apply]

@[simp] theorem diag_zero : diag (0 : ι → ℍ) = 0 := by
  classical
  exact ext (by simp [diag_apply])

@[simp] theorem diag_one : diag (1 : ι → ℍ) = 1 := by
  classical
  exact ext (by simp [diag_apply, one_apply])

theorem diag_add (d e : ι → ℍ) : diag (d+e) = diag d + diag e := by
  classical
  apply ext; intro i j
  by_cases h : i = j <;> simp [diag_apply, h]

theorem diag_smul (t : ℝ) (d : ι → ℍ) : diag (t • d) = t • diag d := by
  classical
  apply ext; intro i j
  by_cases h : i = j <;> simp [diag_apply, h]

theorem diag_mul_apply (d : ι → ℍ) (M : QMat ι κ) (i j) :
    (diag d * M) i j = d i * M i j := by
  classical
  let := Fintype.ofFinite ι
  simp [mul_apply_fintype, diag_apply]

theorem mul_diag_apply (M : QMat κ ι) (d : ι → ℍ) (i j) :
    (M * diag d) i j = M i j * d j := by
  classical
  let := Fintype.ofFinite ι
  simp [mul_apply_fintype, diag_apply]

theorem diag_mul_diag (d e : ι → ℍ) :
    diag d * diag e = diag (fun i => d i * e i) := by
  classical
  apply ext; intro i j
  rw [diag_mul_apply]
  by_cases h : i = j <;> simp [diag_apply, h]

@[simp] theorem adj_diag (d : ι → ℍ) :
    (diag d).adj = diag (fun i => star (d i)) := by
  classical
  apply ext; intro i j
  by_cases h : i = j
  · subst j; simp
  · simp [diag_apply, h, Ne.symm h]

theorem diag_mul_unitCol (d : ι → ℍ) (i) :
    diag d * unitCol i = unitCol i * scalar (d i) := by
  classical
  apply ext; intro j u
  rw [diag_mul_apply, mul_scalar_apply]
  by_cases h : j = i <;> simp [unitCol_apply, h]

theorem diag_mul_inv_diag {d : ι → ℍ} (h : ∀ i, d i ≠ 0) :
    diag d * diag (fun i => (d i)⁻¹) = 1 := by
  rw [diag_mul_diag, ← diag_one]
  congr
  ext1 i
  exact mul_inv_cancel₀ (h i)

theorem inv_diag {d : ι → ℍ} (h : ∀ i, d i ≠ 0) :
    (diag d)⁻¹ = diag (fun i => (d i)⁻¹) :=
  inv_eq_of_mul_eq_one (diag_mul_inv_diag h)

theorem isUnit_diag {d : ι → ℍ} : IsUnit (diag d) ↔ ∀ i, d i ≠ 0 := by
  constructor
  · intro h i hi
    have hh := isUnit_iff_isFullCol.mp h (unitCol i) (by rw [diag_mul_unitCol, hi]; simp)
    have := congrArg norm hh
    simp at this
  · exact fun h => isUnit_of_mul_eq_one (diag_mul_inv_diag h)

theorem entriesIn_diag {S : Type} [SetLike S ℍ] [ZeroMemClass S ℍ] {R : S} {d : ι → ℍ} :
    (diag d).EntriesIn R ↔ ∀ i, d i ∈ R := by
  classical
  constructor
  · intro h i; simpa using h i i
  · intro h i j
    rw [diag_apply]
    split
    · exact h _
    · exact zero_mem _

end QMat

namespace HMat

@[simp] theorem diagonal_diag (d : ι → ℝ) (i) : (diag d).diagonal i = d i := by
  simp [diagonal]

section

def diagL : (ι → ℝ) →L[ℝ] HMat ι where
  toFun := diag
  map_add' d e := by
    classical
    apply ext_apply; intro i j
    by_cases h : i = j <;> simp [QMat.diag_apply, h]
  map_smul' t d := by
    classical
    apply ext_apply; intro i j
    by_cases h : i = j <;> simp [QMat.diag_apply, h]
    rw [Algebra.smul_def]; rfl
  cont := continuous_diag

@[simp] theorem diagL_apply (A : (ι → ℝ)) :
    diagL A = diag A := rfl

@[simp] theorem diag_zero :
    diag (0 : (ι → ℝ)) = 0 := map_zero diagL

@[simp] theorem diag_add (A B : (ι → ℝ)) :
    diag (A+B) = diag A + diag B := map_add diagL A B

@[simp] theorem diag_neg (A : (ι → ℝ)) :
    diag (-A) = -diag A := map_neg diagL A

@[simp] theorem diag_sub (A B : (ι → ℝ)) :
    diag (A-B) = diag A - diag B := map_sub diagL A B

@[simp] theorem diag_smul (t : ℝ) (A : (ι → ℝ)) :
    diag (t • A) = t • diag A := map_smul diagL t A

theorem diag_sum {α : Type*} (s : Finset α) (a : α → (ι → ℝ)) :
    diag (∑ i ∈ s, a i) = ∑ i ∈ s, diag (a i) := map_sum diagL _ _

end

@[simp] theorem diag_one : diag (1 : ι → ℝ) = 1 := by
  classical
  apply ext_apply; intro i j
  simp [QMat.diag_apply, QMat.one_apply]

theorem diag_const (x : ℝ) : diag (fun _ : ι => x) = x • (1 : HMat ι) := by
  rw [show (fun _ : ι => x) = x • (1 : ι → ℝ) from funext fun i => by simp,
    diag_smul, diag_one]

theorem inv_diag {d : ι → ℝ} (h : ∀ i, d i ≠ 0) :
    (diag d)⁻¹ = diag (fun i => (d i)⁻¹) := by
  apply ext
  have hn : ∀ i, (d i : ℍ) ≠ 0 :=
    fun i e => h i (congrArg (fun q : ℍ => q.re) e)
  rw [mat_inv, mat_diag, QMat.inv_diag hn, mat_diag]
  simp

theorem entriesIn_diag {S : Type} [SetLike S ℍ] [ZeroMemClass S ℍ] {R : S} {d : ι → ℝ} :
    (diag d).EntriesIn R ↔ ∀ i, (d i : ℍ) ∈ R := QMat.entriesIn_diag

theorem select_diag (d : ι → ℝ) [Finite κ] {f : κ → ι} (hf : Function.Injective f) :
    (diag d).select f = diag (fun i => d (f i)) := by
  classical
  exact ext_apply fun i j => by simp [QMat.diag_apply, hf.eq_iff]

end HMat
end Finite

namespace HMat

theorem diag_eq_sum [Fintype ι] (d : ι → ℝ) :
    diag d = ∑ i, d i • (QMat.unitCol i).cov := by
  classical
  apply ext_apply; intro i j
  rw [mat_diag, QMat.diag_apply, mat_sum, QMat.sum_apply, Finset.sum_eq_single i]
  · rw [mat_smul, mat_cov, QMat.smul_apply, QMat.col_mul_row_apply]
    by_cases h : i = j
    · subst j; simp [QMat.unitRow_apply, QMat.unitCol_apply]
      rw [Algebra.smul_def, mul_one]; rfl
    · simp [QMat.unitRow_apply, h, Ne.symm h]
  · intro k _ hk
    rw [mat_smul, mat_cov, QMat.smul_apply, QMat.col_mul_row_apply,
      QMat.unitCol_apply, ite_eq_right (Ne.symm hk)]
    simp
  · simp

theorem tr_diag [Fintype ι] (d : ι → ℝ) : (diag d).tr = ∑ i, d i := by
  simp [tr_fintype]

theorem diag_nonneg [Finite ι] {d : ι → ℝ} :
    0 ≤ diag d ↔ ∀ i, 0 ≤ d i := by
  constructor
  · intro h i; simpa using diagonal_nonneg h i
  · intro h
    let := Fintype.ofFinite ι
    rw [diag_eq_sum]
    exact Finset.sum_nonneg fun i _ => smul_nonneg (h i) (QMat.cov_nonneg _)

theorem diag_le_diag [Finite ι] {d e : ι → ℝ} :
    diag d ≤ diag e ↔ ∀ i, d i ≤ e i := by
  rw [← sub_nonneg, ← diag_sub, diag_nonneg]
  simp only [Pi.sub_apply, sub_nonneg]

theorem posDef_diag [Finite ι] {d : ι → ℝ} :
    (diag d).PosDef ↔ ∀ i, 0 < d i := by
  constructor
  · intro h i; simpa using h.diagonal_pos i
  · intro h
    rw [posDef_iff_nonneg_and_isUnit, diag_nonneg, mat_diag, QMat.isUnit_diag]
    exact ⟨fun i => (h i).le, fun i e => (h i).ne' (congrArg (fun q : ℍ => q.re) e)⟩

/-- Diagonal with entries given by `d` on `s`, zero elsewhere. -/
def diagOn (s : Finset ι) (d : ι → ℝ) : HMat ι :=
  (diag fun i : s => d i).pull (.pick s)

@[simp] theorem on_diagOn (s : Finset ι) (d : ι → ℝ) :
    (diagOn s d).On s := on_pull_pick _

@[simp] theorem restr_diagOn (s : Finset ι) (d : ι → ℝ) :
    (diagOn s d).restr s = diag (fun i : s => d i) :=
  pull_pick_restr _

theorem diagOn_apply [DecidableEq ι] (s : Finset ι) (d : ι → ℝ) (i j) :
    diagOn s d i j = if i ∈ s ∧ i = j then (d i : ℍ) else 0 := by
  by_cases hi : i ∈ s
  · by_cases hj : j ∈ s
    · rw [← restr_apply _ s ⟨i, hi⟩ ⟨j, hj⟩, restr_diagOn, mat_diag, QMat.diag_apply]
      simp [hi]
    · rw [(on_diagOn s d).cols.eq_zero hj]
      simp [show i ≠ j from fun e => hj (e ▸ hi)]
  · rw [(on_diagOn s d).rows.eq_zero hi]; simp [hi]

theorem diagonal_diagOn [DecidableEq ι] (s : Finset ι) (d : ι → ℝ) (i) :
    (diagOn s d).diagonal i = if i ∈ s then d i else 0 := by
  by_cases hi : i ∈ s <;> simp [diagonal, diagOn_apply, hi]

section
variable (s : Finset ι)

def diagOnL : (ι → ℝ) →L[ℝ] HMat ι where
  toFun := diagOn s
  map_add' d e := by
    change (diag ((fun i : s => d i) + (fun i : s => e i))).pull _ = _
    rw [diag_add, add_pull]; rfl
  map_smul' t d := by
    change (diag (t • (fun i : s => d i))).pull _ = _
    rw [diag_smul, smul_pull]; rfl
  cont := by unfold diagOn; fun_prop

@[simp] theorem diagOnL_apply (A : (ι → ℝ)) :
    diagOnL s A = diagOn s A := rfl

@[simp] theorem diagOn_zero :
    diagOn s (0 : (ι → ℝ)) = 0 := map_zero (diagOnL s)

@[simp] theorem diagOn_add (A B : (ι → ℝ)) :
    diagOn s (A+B) = diagOn s A + diagOn s B := map_add (diagOnL s) A B

@[simp] theorem diagOn_neg (A : (ι → ℝ)) :
    diagOn s (-A) = -diagOn s A := map_neg (diagOnL s) A

@[simp] theorem diagOn_sub (A B : (ι → ℝ)) :
    diagOn s (A-B) = diagOn s A - diagOn s B := map_sub (diagOnL s) A B

@[simp] theorem diagOn_smul (t : ℝ) (A : (ι → ℝ)) :
    diagOn s (t • A) = t • diagOn s A := map_smul (diagOnL s) t A

theorem diagOn_sum {α : Type*} (u : Finset α) (a : α → (ι → ℝ)) :
    diagOn s (∑ i ∈ u, a i) = ∑ i ∈ u, diagOn s (a i) := map_sum (diagOnL s) _ _

end

@[fun_prop] theorem continuous_diagOn (s : Finset ι) : Continuous (diagOn s) :=
  (diagOnL s).continuous

theorem diagOn_nonneg {s : Finset ι} {d : ι → ℝ} :
    0 ≤ diagOn s d ↔ ∀ i ∈ s, 0 ≤ d i := by
  rw [← (on_diagOn s d).restr_nonneg_iff, restr_diagOn, diag_nonneg]
  simp

theorem posDefOn_diagOn {s : Finset ι} {d : ι → ℝ} :
    (diagOn s d).PosDefOn s ↔ ∀ i ∈ s, 0 < d i := by
  rw [← posDef_restr_iff, restr_diagOn, posDef_diag]
  simp

end HMat
end OAI.NumberTheory.BSD.RADCOM
