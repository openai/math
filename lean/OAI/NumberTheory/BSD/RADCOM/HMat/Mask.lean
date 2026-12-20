module
public import OAI.NumberTheory.BSD.RADCOM.HMat.Defs
public import OAI.NumberTheory.BSD.RADCOM.QMat.Mask
import OAI.NumberTheory.BSD.RADCOM.QMat.Coords

/-! # Coordinate projections and Hermitian matrices -/

@[expose] public noncomputable section

namespace OAI.NumberTheory.BSD.RADCOM.HMat

open scoped Quaternion Classical

variable {ι κ : Type}

/-- Keep the square submatrix on the given set of axes; all other entries become zero. -/
def onSet (s : Set ι) (A : HMat ι) : HMat ι :=
  ⟨(A.mat.rowsOn s).colsOn s, by simp [QMat.colsOn_rowsOn]⟩

variable (s : Set ι) (t : Set κ) (A B : HMat ι)

-- Not simp; keep opaque for `On`, `Graded`, `EntriesIn` APIs.
theorem mat_onSet : (A.onSet s).mat = (A.mat.rowsOn s).colsOn s := rfl

theorem onSet_apply (i j : ι) [Decidable (i ∈ s ∧ j ∈ s)] :
    A.onSet s i j = if i ∈ s ∧ j ∈ s then A i j else 0 := by
  by_cases h : j ∈ s <;> simp [mat_onSet, QMat.colsOn_apply, QMat.rowsOn_apply, h]

theorem onSet_ne_zero_iff (i j : ι) :
    A.onSet s i j ≠ 0 ↔ i ∈ s ∧ j ∈ s ∧ A i j ≠ 0 := by
  simp [onSet_apply]

@[simp] theorem onSet_univ : A.onSet Set.univ = A := by
  apply ext; simp [mat_onSet]

@[simp] theorem onSet_empty : A.onSet ∅ = 0 := by
  apply ext; simp [mat_onSet]

theorem onSet_onSet (t : Set ι) :
    (A.onSet s).onSet t = A.onSet (s ∩ t) := by
  apply ext
  rw [mat_onSet, mat_onSet, mat_onSet, ← QMat.colsOn_rowsOn, QMat.rowsOn_rowsOn,
    QMat.colsOn_colsOn]

@[simp] theorem onSet_idem : (A.onSet s).onSet s = A.onSet s := by
  rw [onSet_onSet, Set.inter_self]

@[simp] theorem onSet_zero : (0 : HMat ι).onSet s = 0 := by
  apply ext; simp [mat_onSet]

@[simp] theorem onSet_add : (A+B).onSet s = A.onSet s + B.onSet s := by
  apply ext; simp [mat_onSet]

@[simp] theorem onSet_neg : (-A).onSet s = -A.onSet s := by
  apply ext; simp [mat_onSet]

@[simp] theorem onSet_sub : (A-B).onSet s = A.onSet s - B.onSet s := by
  apply ext; simp [mat_onSet]

@[simp] theorem onSet_smul (r : ℝ) : (r • A).onSet s = r • A.onSet s := by
  apply ext; simp [mat_onSet]

@[simp] theorem onSet_rat_smul (r : ℚ) : (r • A).onSet s = r • A.onSet s := by
  apply ext; simp [mat_onSet]

@[simp] theorem onSet_sum {α : Type*} (u : Finset α) (a : α → HMat ι) :
    (∑ i ∈ u, a i).onSet s = ∑ i ∈ u, (a i).onSet s := by
  apply ext; simp [mat_onSet]

/-- onSet as a linear map. -/
def onSetLinear : HMat ι →ₗ[ℝ] HMat ι where
  toFun := onSet s
  map_add' := onSet_add s
  map_smul' r A := onSet_smul s A r

@[simp] theorem onSetLinear_apply : onSetLinear s A = A.onSet s := rfl

theorem onSet_coe (u : Finset ι) : A.onSet u = A.pull (QMat.diagId u) := by
  apply ext
  rw [mat_onSet, mat_pull, QMat.colsOn_coe, QMat.rowsOn_coe, QMat.adj_diagId]

theorem onSet_eq_self_iff_rowsOn : A.onSet s = A ↔ A.mat.rowsOn s = A.mat := by
  rw [← mat_inj, mat_onSet]
  constructor
  · intro h
    conv_lhs => rw [← h, ← QMat.colsOn_rowsOn, QMat.rowsOn_idem]
    exact h
  · intro h
    rw [h, ← QMat.adj_eq_iff, QMat.adj_colsOn, adj_mat, h]

theorem onSet_eq_self_iff_colsOn : A.onSet s = A ↔ A.mat.colsOn s = A.mat := by
  rw [onSet_eq_self_iff_rowsOn, ← QMat.adj_eq_iff, QMat.adj_rowsOn, adj_mat]

@[simp] theorem onSet_eq_self_coe (u : Finset ι) : A.onSet ↑u = A ↔ A.On u := by
  change _ ↔ A.mat.Rows u ∧ A.mat.Cols u
  rw [← QMat.rowsOn_eq_self_coe, ← QMat.colsOn_eq_self_coe,
    ← onSet_eq_self_iff_rowsOn, ← onSet_eq_self_iff_colsOn, and_self]

@[simp] theorem on_onSet_coe (u : Finset ι) : (A.onSet u).On u :=
  (onSet_eq_self_coe ..).mp (onSet_idem ..)

section
variable {A}

theorem On.onSet {u} (h : A.On u) : (A.onSet s).On u :=
  ⟨(h.1.rowsOn _).colsOn _, (h.2.rowsOn _).colsOn _⟩

theorem On.onSet_eq_filter {u} (h : A.On u) [DecidablePred (· ∈ s)] :
    A.onSet s = A.onSet (u.filter (· ∈ s)) := by
  rw [Finset.coe_filter]
  change _ = A.onSet (↑u ∩ s)
  rw [← onSet_onSet, (onSet_eq_self_coe ..).mpr h]

theorem On.onSet_filter {u} (h : A.On u) [DecidablePred (· ∈ s)] :
    (A.onSet s).On (u.filter (· ∈ s)) := by
  rw [h.onSet_eq_filter s]; exact on_onSet_coe ..

theorem EntriesIn.onSet {S : Type} [SetLike S ℍ] [ZeroMemClass S ℍ] {U : S}
    (h : A.EntriesIn U) : (A.onSet s).EntriesIn U :=
  (QMat.EntriesIn.rowsOn _ h).colsOn _

end

theorem onSet_pull (M : QMat ι κ) : (A.pull M).onSet t = A.pull (M.colsOn t) := by
  apply ext
  rw [mat_onSet, mat_pull, mat_pull, QMat.rowsOn_mul, QMat.rowsOn_mul, QMat.colsOn_mul,
    QMat.adj_colsOn]

theorem onSet_push (M : QMat κ ι) : (A.push M).onSet t = A.push (M.rowsOn t) := by
  apply ext
  rw [mat_onSet, mat_push, mat_push, QMat.rowsOn_mul, QMat.rowsOn_mul, QMat.colsOn_mul,
    QMat.adj_rowsOn]

theorem pull_onSet (M : QMat ι κ) : (A.onSet s).pull M = A.pull (M.rowsOn s) := by
  apply ext
  rw [mat_pull, mat_onSet, mat_pull, ← QMat.colsOn_mul, QMat.mul_rowsOn,
    ← QMat.mul_rowsOn, QMat.adj_rowsOn]

theorem push_onSet (M : QMat κ ι) : (A.onSet s).push M = A.push (M.colsOn s) := by
  apply ext
  rw [mat_push, mat_onSet, mat_push, ← QMat.colsOn_mul, QMat.mul_rowsOn,
    ← QMat.mul_rowsOn, QMat.adj_colsOn]

theorem onSet_sq (M : QMat ι κ) : M.sq.onSet t = (M.colsOn t).sq := by
  apply ext
  rw [mat_onSet, mat_sq, mat_sq, QMat.rowsOn_mul, QMat.colsOn_mul, QMat.adj_colsOn]

theorem onSet_cov (M : QMat ι κ) : M.cov.onSet s = (M.rowsOn s).cov := by
  apply ext
  rw [mat_onSet, mat_cov, mat_cov, QMat.rowsOn_mul, QMat.colsOn_mul, QMat.adj_rowsOn]

theorem quad_onSet (x : QCol ι) : (A.onSet s).quad x = A.quad (x.rowsOn s) :=
  congrArg tr (pull_onSet s A x)

theorem onSet_mono : Monotone (onSet s) := by
  intro A B h x; rw [quad_onSet, quad_onSet]; exact h _

theorem onSet_nonneg {A : HMat ι} (h : 0 ≤ A) : 0 ≤ A.onSet s :=
  (onSet_zero s).ge.trans (onSet_mono s h)

theorem posDefOn_onSet {u : Finset ι} (hu : ↑u ⊆ s) :
    (A.onSet s).PosDefOn u ↔ A.PosDefOn u := by
  unfold PosDefOn
  refine forall_congr' fun x => forall_congr' fun hx => ?_
  have : x.rowsOn s = x := (QMat.rowsOn_eq_self ..).mpr fun _ _ p => hu (hx p)
  rw [quad_onSet, this]

theorem PosDefOn.onSet_filter {A : HMat ι} {u : Finset ι} (h : A.PosDefOn u)
    [DecidablePred (· ∈ s)] :
    (A.onSet s).PosDefOn (u.filter (· ∈ s)) := by
  rw [posDefOn_onSet _ _ (fun _ hi => (Finset.mem_filter.mp hi).2)]
  intro x hx
  exact h (hx.mono (Finset.filter_subset ..))

end OAI.NumberTheory.BSD.RADCOM.HMat
