module
public import OAI.NumberTheory.BSD.RADCOM.C05.Probe.Defs

/-!
# Block-pair algebra in probe coordinates

`P.frame Q M` embeds a pair of rectangular blocks, rows
indexed along P, columns along Q. Multiplication, trace,
vector and quadratic actions. Specializations to `P.lift`,
`P.drop`.

See `OAI.NumberTheory.BSD.RADCOM.C05.Probe.Support` for API on `Kinds.Valid`,
`Kinds.Pin` etc.
-/

@[expose] public noncomputable section
namespace OAI.NumberTheory.BSD.RADCOM.C05.ProbeCoords
open Energy
open scoped Quaternion RealInnerProductSpace
open scoped Matrix

variable {u v w : Dims kindBlocks} (P : ProbeCoords v)
variable (Q : ProbeCoords w) (T : ProbeCoords u)
variable {i j : kindBlocks}

theorem mem_axes (a : ℕ) :
    a ∈ P.axes ↔ ∃ i j, P.axis i j = a := by
  simp [axes]

@[simp] theorem axis_mem_axes (i j) : P.axis i j ∈ P.axes :=
  (P.mem_axes _).mpr ⟨i,j,rfl⟩

theorem axis_injective (i) : Function.Injective (P.axis i) := by
  intro x y h
  have : (⟨i,x⟩ : Σ i, v i) = ⟨i,y⟩ := P.inj h
  simpa using this

theorem axis_ne (hne : i ≠ j) (a b) : P.axis i a ≠ P.axis j b :=
  fun he => hne (congrArg Sigma.fst (P.inj he : (⟨i,a⟩ : Σ i, v i) = ⟨j,b⟩))

@[simp] theorem proj_mul_adj (i) : P.proj i * (P.proj i).adj = 1 :=
  QMat.select_mul_adj (P.axis_injective i)

theorem proj_mul_adj_of_ne (hne : i ≠ j) : P.proj i * (P.proj j).adj = 0 := by
  apply QMat.ext; intro a b
  rw [proj, proj, QMat.mul_adj_select_apply, QMat.select_apply, ite_eq_right (P.axis_ne hne a b)]
  rfl

theorem proj_mul_apply {α} (i) (A : QMat ℕ α) (a b) :
    (P.proj i * A) a b = A (P.axis i a) b :=
  QMat.select_mul_apply ..

theorem mul_adj_proj_apply {α} (A : QMat α ℕ) (i a b) :
    (A * (P.proj i).adj) a b = A a (P.axis i b) :=
  QMat.mul_adj_select_apply ..

theorem proj_cols (i) : (P.proj i).Cols P.axes :=
  QMat.cols_select (P.axis_mem_axes i)

/-- A pair of real rectangular matrices. -/
abbrev BlockPair (v w : Dims kindBlocks) := (i : kindBlocks) → Matrix (v i) (w i) ℝ

/-- Embed a pair of rectangular blocks into the global matrix. -/
def frame : BlockPair v w →ₗ[ℝ] QMat ℕ ℕ where
  toFun M := ∑ i, (P.proj i).adj * QMat.ofReal (M i) * Q.proj i
  map_add' _ _ := by simp [QMat.mul_add, QMat.add_mul, Finset.sum_add_distrib]
  map_smul' _ _ := by simp

theorem frame_eq (M) :
    P.frame Q M = ∑ i, (P.proj i).adj * QMat.ofReal (M i) * Q.proj i := rfl

theorem mat_lift (X : Form v) :
    (P.lift X).mat = P.frame P (fun i => (X i).mat) := by
  rw [lift_eq, HMat.mat_sum]
  rfl

theorem adj_frame (M) :
    (P.frame Q M).adj = Q.frame P (fun i => (M i)ᵀ) := by
  simp [frame_eq, QMat.mul_assoc]

theorem proj_mul_frame (M) (i) :
    P.proj i * P.frame Q M = QMat.ofReal (M i) * Q.proj i := by
  rw [frame_eq, QMat.mul_sum, Finset.sum_eq_single i]
  · rw [← QMat.mul_assoc, ← QMat.mul_assoc, proj_mul_adj, QMat.one_mul]
  · intro j _ hne
    rw [← QMat.mul_assoc, ← QMat.mul_assoc, proj_mul_adj_of_ne _ hne.symm,
      QMat.zero_mul, QMat.zero_mul]
  · simp

theorem frame_mul_adj_proj (M) (i) :
    P.frame Q M * (Q.proj i).adj = (P.proj i).adj * QMat.ofReal (M i) := by
  apply Function.LeftInverse.injective QMat.adj_adj
  rw [QMat.adj_mul, QMat.adj_adj, adj_frame, proj_mul_frame,
    QMat.adj_mul, QMat.adj_ofReal, QMat.adj_adj]

theorem frame_mul_frame (M : BlockPair v w) (N : BlockPair w u) :
    P.frame Q M * Q.frame T N = P.frame T (fun i => M i * N i) := by
  rw [frame_eq, QMat.sum_mul, frame_eq P]
  refine Finset.sum_congr rfl fun i _ => ?_
  rw [QMat.mul_assoc, proj_mul_frame, QMat.ofReal_mul,
    ← QMat.mul_assoc, QMat.mul_assoc (P.proj i).adj]

@[simp] theorem frame_apply (M) (i a b) :
    P.frame Q M (P.axis i a) (Q.axis i b) = M i a b := by
  rw [← proj_mul_apply, ← mul_adj_proj_apply, proj_mul_frame,
    QMat.mul_assoc, proj_mul_adj, QMat.mul_one]
  rfl

theorem frame_apply_of_ne (M) (hne : i ≠ j) (a b) :
    P.frame Q M (P.axis i a) (Q.axis j b) = 0 := by
  rw [← proj_mul_apply, ← mul_adj_proj_apply, proj_mul_frame,
    QMat.mul_assoc, proj_mul_adj_of_ne _ hne, QMat.mul_zero]
  rfl

@[simp] theorem lift_apply (X : Form v) (i a b) :
    P.lift X (P.axis i a) (P.axis i b) = (X i).mat a b := by
  rw [mat_lift, frame_apply]

theorem lift_apply_of_ne (X : Form v) (hne : i ≠ j) (a b) :
    P.lift X (P.axis i a) (P.axis j b) = 0 := by
  rw [mat_lift, frame_apply_of_ne _ _ _ hne]

theorem frame_injective : Function.Injective (P.frame Q) := by
  intro M N e
  funext i
  ext a b
  have h : ((M i a b : ℝ) : ℍ) = N i a b := by
    rw [← P.frame_apply Q, ← P.frame_apply Q, e]
  exact congrArg QuaternionAlgebra.re h

theorem frame_inj {M N} : P.frame Q M = P.frame Q N ↔ M = N :=
  (P.frame_injective Q).eq_iff

@[simp] theorem frame_rows (M) : (P.frame Q M).Rows P.axes := by
  rw [frame_eq]
  refine Finset.sum_induction _ (fun M => QMat.Rows M P.axes)
    (fun _ _ h => h.add) (QMat.rows_zero _) fun i _ => ?_
  exact (((P.proj_cols i).adj).mul _).mul _

@[simp] theorem frame_cols (M) : (P.frame Q M).Cols Q.axes := by
  rw [← QMat.rows_adj, adj_frame]
  apply frame_rows

@[simp] theorem on_lift (X : Form v) : (P.lift X).On P.axes := by
  rw [HMat.On, QMat.On, mat_lift]
  exact ⟨P.frame_rows P _, P.frame_cols P _⟩

@[simp] theorem drop_apply (A) (i a b) :
    (P.drop A i).mat a b = (A (P.axis i a) (P.axis i b)).re := by
  rw [drop_eq, HMat.real_apply, HMat.mat_push, mul_adj_proj_apply, proj_mul_apply]

@[simp] theorem drop_lift (X : Form v) : P.drop (P.lift X) = X := by
  ext
  simp

theorem lift_injective : Function.Injective P.lift :=
  Function.LeftInverse.injective P.drop_lift

@[simp] theorem lift_inj {X Y} : P.lift X = P.lift Y ↔ X = Y :=
  P.lift_injective.eq_iff

@[simp] theorem col_apply (i x a b) :
    P.col i x (P.axis i a) b = x a := by
  rw [← proj_mul_apply, col_eq, ← QMat.mul_assoc, proj_mul_adj,
    QMat.one_mul, QMat.realCol_apply]

theorem col_apply_of_ne (hne : i ≠ j) (x a b) :
    P.col i x (P.axis j a) b = 0 := by
  rw [← proj_mul_apply, col_eq, ← QMat.mul_assoc,
    proj_mul_adj_of_ne _ hne.symm, QMat.zero_mul]
  rfl

@[simp] theorem col_rows (i x) : (P.col i x).Rows P.axes := by
  rw [col_eq]
  exact (P.proj_cols i).adj.mul _

@[simp] theorem read_col (i x) : P.read i (P.col i x) = x := by
  funext a; rw [read_eq, col_apply]; rfl

theorem col_injective (i) : Function.Injective (P.col i) :=
  Function.LeftInverse.injective (P.read_col i)

@[simp] theorem col_inj {i x y} : P.col i x = P.col i y ↔ x = y :=
  (P.col_injective i).eq_iff

theorem frame_mul_col (M : BlockPair v w) (i x) :
    P.frame Q M * Q.col i x = P.col i ((M i) *ᵥ x) := by
  rw [col_eq, ← QMat.mul_assoc, frame_mul_adj_proj, QMat.mul_assoc,
    ← QMat.vec_def, QMat.ofReal_vec]
  exact (P.col_eq _ _).symm

theorem lift_mul_col (X : Form v) (i x) :
    (P.lift X).mat * P.col i x = P.col i ((X i).mat *ᵥ x) := by
  rw [mat_lift, frame_mul_col]

theorem lift_mono : Monotone P.lift := by
  intro X Y h
  rw [lift_eq, lift_eq]
  exact Finset.sum_le_sum fun i _ =>
    HMat.pull_mono _ (SymMat.monotone_toHMat (h i))

theorem drop_mono : Monotone P.drop := by
  intro A B h i
  rw [drop_eq, drop_eq]
  exact HMat.monotone_real (HMat.push_mono _ h)

theorem drop_nonneg {A} (h : 0 ≤ A) : 0 ≤ P.drop A :=
  (map_zero P.drop).symm.le.trans (P.drop_mono h)

@[simp] theorem lift_le {X Y} : P.lift X ≤ P.lift Y ↔ X ≤ Y :=
  ⟨fun h => by simpa using P.drop_mono h, fun h => P.lift_mono h⟩

@[simp] theorem lift_nonneg {X} : 0 ≤ P.lift X ↔ 0 ≤ X := by
  rw [← map_zero P.lift, lift_le]

theorem inner_lift (X) (A) :
    ⟪P.lift X, A⟫ = X.dot (P.drop A) := by
  rw [lift_eq, sum_inner, Form.dot_eq]
  refine Finset.sum_congr rfl fun i _ => ?_
  rw [HMat.inner_pull, drop_eq, real_inner_comm, HMat.inner_toHMat, SymMat.dot_comm]

theorem tr_lift_mul (X) (A : HMat ℕ) :
    ((P.lift X).mat * A.mat).tr = X.dot (P.drop A) :=
  (HMat.inner_eq_tr ..).symm.trans (P.inner_lift ..)

@[simp] theorem inner_lift_lift (X Y) :
    ⟪P.lift X, P.lift Y⟫ = X.dot Y := by
  rw [inner_lift, drop_lift]

@[simp] theorem lift_one : P.lift 1 = HMat.diagId P.axes := by
  apply HMat.ext_apply; intro a b
  by_cases ha : a ∈ P.axes
  · by_cases hb : b ∈ P.axes
    · obtain ⟨i,x,rfl⟩ := (P.mem_axes _).mp ha
      obtain ⟨j,y,rfl⟩ := (P.mem_axes _).mp hb
      rw [HMat.mat_diagId, QMat.diagId_apply]
      by_cases h : i = j
      · subst j
        simp [Matrix.one_apply, (P.axis_injective _).eq_iff, apply_ite]
      · simp [P.lift_apply_of_ne _ h, P.axis_ne h]
    rw [(P.on_lift _).2.eq_zero hb, HMat.mat_diagId, (QMat.cols_diagId _).eq_zero hb]
  rw [(P.on_lift _).1.eq_zero ha, HMat.mat_diagId, (QMat.rows_diagId _).eq_zero ha]

theorem tr_lift (X) : (P.lift X).tr = X.dot 1 := by
  rw [← P.inner_lift_lift, HMat.inner_eq_tr, lift_one, HMat.mat_diagId,
    (P.on_lift _).2.mul_diagId]
  rfl

theorem quad_col (A) (i x) :
    (A : HMat ℕ).quad (P.col i x) = (P.drop A).ev i x x := by
  rw [Form.ev_eq, drop_eq, HMat.ev_real_self, HMat.push_quad, col_eq]

@[simp] theorem lift_quad_col (X) (i x) :
    (P.lift X).quad (P.col i x) = X.ev i x x := by
  rw [quad_col, drop_lift]

theorem lift_sq (i x) :
    P.lift (Form.sq v i x) = (P.col i x).cov := by
  refine ext_inner_right ℝ fun A => ?_
  rw [inner_lift, Form.sq_dot, real_inner_comm, HMat.inner_cov, quad_col]

theorem pull_lift (S : Subst v w) (X : Form v) :
    (P.lift X).pull (P.frame Q S.mat) = Q.lift (S.pull X) := by
  apply HMat.ext
  rw [HMat.mat_pull, mat_lift, mat_lift, adj_frame, frame_mul_frame, frame_mul_frame]
  rfl

theorem push_lift (S : Subst v w) (X : Form w) :
    (Q.lift X).push (P.frame Q S.mat) = P.lift (S.push X) := by
  rw [← HMat.pull_adj, adj_frame]
  exact Q.pull_lift P S.transpose X

/-- Read the resolvent identity blockwise after lifting. -/
theorem lift_eq_mul_mul_iff (X A B C : Form v) :
    (P.lift X).mat = (P.lift A).mat * (P.lift B).mat * (P.lift C).mat ↔
      ∀ i, (X i).mat = (A i).mat * (B i).mat * (C i).mat := by
  rw [mat_lift, mat_lift, mat_lift, mat_lift, frame_mul_frame, frame_mul_frame,
    frame_inj, funext_iff]

end OAI.NumberTheory.BSD.RADCOM.C05.ProbeCoords
