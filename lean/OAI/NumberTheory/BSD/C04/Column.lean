module
public import OAI.NumberTheory.BSD.C04.ColSq
public import Mathlib.LinearAlgebra.Matrix.IsDiag

@[expose] public noncomputable section

namespace OAI.NumberTheory.BSD

variable {ι κ α R : Type*}

namespace Herm

/-- Diagonal width. -/
def IsDiag [Star R] [Zero R] (A : Herm ι R) : Prop :=
  A.mat.IsDiag

variable [Ring R] [StarRing R] {A B : Herm ι R}

@[simp] theorem isDiag_zero : (0 : Herm ι R).IsDiag := Matrix.isDiag_zero

@[simp] theorem isDiag_one : (1 : Herm ι R).IsDiag := by
  classical
  rw [IsDiag, mat_one]
  exact Matrix.isDiag_one

@[simp] theorem isDiag_diag [TrivialStar R] (v : ι → R) : (diag v).IsDiag := by
  classical
  rw [IsDiag, mat_diag]
  exact Matrix.isDiag_diagonal _

theorem IsDiag.diag [TrivialStar R] (h : A.IsDiag) :
    diag (fun i => A i i) = A := by
  classical
  apply mat_injective
  rw [mat_diag]
  exact Matrix.IsDiag.diagonal_diag h

theorem IsDiag.neg (h : A.IsDiag) : (-A).IsDiag := Matrix.IsDiag.neg h

theorem IsDiag.add (h : A.IsDiag) (k : B.IsDiag) : (A + B).IsDiag := Matrix.IsDiag.add h k

theorem IsDiag.sub (h : A.IsDiag) (k : B.IsDiag) : (A - B).IsDiag := Matrix.IsDiag.sub h k

theorem IsDiag.smul {S : Type*} [Semiring S] [Star S] [TrivialStar S] [Module S R] [StarModule S R]
    (s : S) (h : A.IsDiag) : (s • A).IsDiag := Matrix.IsDiag.smul s h

@[simp] theorem isDiag_reindex (e : ι ≃ κ) : (A.reindex e).IsDiag ↔ A.IsDiag := by
  constructor
  · intro h i j hij
    have := h (e.injective.ne hij)
    simpa only [reindex_apply, Equiv.symm_apply_apply] using this
  · intro h
    exact Matrix.IsDiag.submatrix h e.symm.injective

@[simp] theorem isDiag_block {C : Herm κ R} :
    (A.block C).IsDiag ↔ A.IsDiag ∧ C.IsDiag := by
  simp [IsDiag, Matrix.isDiag_fromBlocks_iff]

theorem IsDiag.block {C : Herm κ R} (h : A.IsDiag) (k : C.IsDiag) :
    (A.block C).IsDiag := isDiag_block.mpr ⟨h, k⟩

@[simp] theorem isDiag_pad (e : ι ↪ κ) :
    (A.pad e).IsDiag ↔ A.IsDiag := by simp [pad]

end Herm

/-- Signed coordinate axis. -/
@[ext]
structure SignedAxis (ι : Type*) where
  idx : ι
  sign : ℤˣ

namespace SignedAxis

instance : InvolutiveNeg (SignedAxis ι) where
  neg i := ⟨i.idx, -i.sign⟩
  neg_neg i := congrArg (mk _) (_root_.neg_neg i.sign)

/-- Positive axis. -/
def pos (i : ι) : SignedAxis ι := ⟨i, 1⟩

variable (i j : SignedAxis ι)

@[simp] theorem idx_neg : (-i).idx = i.idx := rfl
@[simp] theorem sign_neg : (-i).sign = -i.sign := rfl

@[simp] theorem idx_pos (k : ι) : (pos k).idx = k := rfl
@[simp] theorem sign_pos (k : ι) : (pos k).sign = 1 := rfl

@[elab_as_elim]
theorem inductionOn {P : SignedAxis ι → Prop}
    (posCase : ∀ k, P (pos k)) (negCase : ∀ k, P (-pos k)) : P i := by
  obtain ⟨k, u⟩ := i
  rcases Int.units_eq_one_or u with rfl | rfl
  · exact posCase k
  · exact negCase k

/-- Padding signed axis. -/
def pad (e : ι ↪ κ) : SignedAxis κ := ⟨e i.idx, i.sign⟩

@[simp] theorem idx_pad (e : ι ↪ κ) : (i.pad e).idx = e i.idx := rfl
@[simp] theorem sign_pad (e : ι ↪ κ) : (i.pad e).sign = i.sign := rfl
@[simp] theorem pad_pos (k : ι) (e : ι ↪ κ) : (pos k).pad e = pos (e k) := rfl
@[simp] theorem pad_neg (e : ι ↪ κ) : (-i).pad e = -(i.pad e) := rfl

/-- Column of one signed axis. -/
def col : Col ι :=
  if i.sign = 1 then Col.axis i.idx else -Col.axis i.idx

@[simp] theorem col_pos (k : ι) : (pos k).col = Col.axis k := by simp [col]
@[simp] theorem col_neg : (-i).col = -i.col := by
  induction i using SignedAxis.inductionOn <;> simp [col]

theorem pad_col (e : ι ↪ κ) : i.col.pad e = (i.pad e).col := by
  induction i using SignedAxis.inductionOn <;> simp [Col.pad_axis, Col.pad_neg]

set_option backward.isDefEq.respectTransparency false in
theorem col_apply [DecidableEq ι] (k : ι) :
    i.col k = if k = i.idx then i.sign.val else 0 := by
  induction i using SignedAxis.inductionOn <;> simp [Col.axis_apply, apply_ite Neg.neg]

@[simp] theorem col_idx : i.col i.idx = i.sign.val := by
  classical
  rw [col_apply, ite_eq_left rfl]

theorem col_of_ne {k : ι} (h : k ≠ i.idx) : i.col k = 0 := by
  classical
  rw [col_apply, ite_eq_right h]

@[simp] theorem support_col : i.col.support = {i.idx} := by
  induction i using SignedAxis.inductionOn <;> simp

theorem parallel_axis : i.col.Parallel (Col.axis i.idx) := by
  induction i using SignedAxis.inductionOn <;> simp

@[simp] theorem parallel_col : i.col.Parallel j.col ↔ i.idx = j.idx := by
  refine ⟨fun h => ?_, fun h => i.parallel_axis.trans ?_⟩
  · have := h.congr Col.support Col.support_neg
    simpa using this
  · rw [h]; exact j.parallel_axis.symm

theorem col_injective : Function.Injective (@col ι) := by
  intro i j h
  have e := (parallel_col i j).mp (.inl h)
  apply SignedAxis.ext e
  exact Units.ext (by rw [← col_idx, ← col_idx, e, h])

/-- Sum column when indices are distinct (first signed axis otherwise). -/
def pair : Col ι :=
  let p := if i.sign = j.sign then Col.pair i.idx j.idx else Col.diff i.idx j.idx
  if i.sign = 1 then p else -p

@[simp] theorem pair_pos_pos (k l : ι) :
    (pos k).pair (pos l) = Col.pair k l := by simp [pair]
@[simp] theorem pair_pos_neg (k l : ι) :
    (pos k).pair (-pos l) = Col.diff k l := by simp [pair]
@[simp] theorem pair_neg_pos (k l : ι) :
    (-pos k).pair (pos l) = -Col.diff k l := by simp [pair]
@[simp] theorem pair_neg_neg :
    (-i).pair (-j) = -(i.pair j) := by
  induction i using SignedAxis.inductionOn <;> induction j using SignedAxis.inductionOn <;>
    simp [pair]

theorem pad_pair (e : ι ↪ κ) : (i.pair j).pad e = (i.pad e).pair (j.pad e) := by
  induction i using SignedAxis.inductionOn <;> induction j using SignedAxis.inductionOn <;>
    simp [Col.pad_pair, Col.pad_diff, Col.pad_neg]

variable {i j}

theorem pair_eq_left (h : i.idx = j.idx) : i.pair j = i.col := by simp [pair, h, col]

theorem pair_apply (h : i.idx ≠ j.idx) (k : ι) :
    i.pair j k = i.col k + j.col k := by
  induction i using SignedAxis.inductionOn <;> induction j using SignedAxis.inductionOn <;>
    simp only [idx_neg, idx_pos] at h <;>
    simp [Col.pair_apply h, Col.diff_apply h, sub_eq_add_neg, add_comm]

theorem vec_pair (h : i.idx ≠ j.idx) [AddGroupWithOne R] :
    (i.pair j).vec R = i.col.vec R + j.col.vec R := by
  funext k; simp [pair_apply h]

theorem pair_comm (h : i.idx ≠ j.idx) : i.pair j = j.pair i :=
  Col.ext <| fun _ => by rw [pair_apply h, pair_apply h.symm, add_comm]

@[simp] theorem pair_idx_left (i j : SignedAxis ι) :
    i.pair j i.idx = i.sign.val := by
  by_cases h : i.idx = j.idx
  · rw [pair_eq_left h, col_idx]
  · rw [pair_apply h, col_idx, col_of_ne j h, add_zero]

end SignedAxis

namespace Col

/-- Single signed axis. -/
def IsAxis (v : Col ι) : Prop :=
  ∃ i : SignedAxis ι, v = i.col

/-- Single signed axis or sum of two signed axes on distinct indices. -/
def Allowed (v : Col ι) : Prop :=
  v.IsAxis ∨ ∃ i j : SignedAxis ι, i.idx ≠ j.idx ∧ v = i.pair j

variable {v : Col ι}

theorem IsAxis.allowed (h : v.IsAxis) : v.Allowed := .inl h

theorem IsAxis.neg (h : v.IsAxis) : (-v).IsAxis := by
  obtain ⟨i, rfl⟩ := h
  exact ⟨-i, by simp⟩

theorem Allowed.neg (h : v.Allowed) : (-v).Allowed := by
  rcases h with h|⟨i, j, hij, rfl⟩
  · exact h.neg.allowed
  · exact .inr ⟨-i, -j, hij, by simp⟩

@[simp] theorem isAxis_neg : (-v).IsAxis ↔ v.IsAxis :=
  ⟨fun h => by simpa using h.neg, IsAxis.neg⟩

@[simp] theorem allowed_neg : (-v).Allowed ↔ v.Allowed :=
  ⟨fun h => by simpa using h.neg, Allowed.neg⟩

theorem IsAxis.pad (h : v.IsAxis) (e : ι ↪ κ) : (v.pad e).IsAxis := by
  obtain ⟨i, rfl⟩ := h
  exact ⟨_, i.pad_col e⟩

theorem Allowed.pad (h : v.Allowed) (e : ι ↪ κ) : (v.pad e).Allowed := by
  rcases h with h|⟨i, j, hij, rfl⟩
  · exact (h.pad e).allowed
  · exact .inr ⟨_, _, e.injective.ne hij, i.pad_pair j e⟩

private theorem lift_pad (e : ι ↪ κ) (i : SignedAxis κ) (hi : (v.pad e) i.idx ≠ 0) :
    ∃ j : SignedAxis ι, j.pad e = i := by
  have : i.idx ∈ Set.range e := by
    by_contra h; exact hi (v.pad_apply_of_notMem e h)
  obtain ⟨k, hk⟩ := this
  exact ⟨⟨k, i.sign⟩, SignedAxis.ext hk rfl⟩

@[simp] theorem isAxis_pad_iff (e : ι ↪ κ) : (v.pad e).IsAxis ↔ v.IsAxis := by
  refine ⟨?_, fun h => h.pad e⟩
  rintro ⟨i, hi⟩
  obtain ⟨j, rfl⟩ := lift_pad (v := v) e i (by simp [hi])
  exact ⟨j, pad_injective e (hi.trans (j.pad_col _).symm)⟩

@[simp] theorem allowed_pad_iff (e : ι ↪ κ) : (v.pad e).Allowed ↔ v.Allowed := by
  refine ⟨?_, fun h => h.pad e⟩
  rintro (h|⟨i, j, hij, hv⟩)
  · exact ((isAxis_pad_iff _).mp h).allowed
  obtain ⟨i, rfl⟩ := lift_pad (v := v) e i (by simp [hv])
  obtain ⟨j, rfl⟩ := lift_pad (v := v) e j
    (by simp [hv, SignedAxis.pair_comm hij])
  exact .inr ⟨i, j, fun h => hij (congrArg e h),
    pad_injective e (hv.trans (i.pad_pair _ _).symm)⟩

theorem IsAxis.sq (h : v.IsAxis) [Ring R] [StarRing R] : (v.sq R).IsDiag := by
  obtain ⟨i, rfl⟩ := h
  intro k l hkl
  by_cases hk : k = i.idx
  · subst k; simp [sq_apply, i.col_of_ne hkl.symm]
  · simp [sq_apply, i.col_of_ne hk]

@[simp] theorem isAxis_axis (k : ι) : (axis k).IsAxis :=
  ⟨.pos k, by simp⟩

@[simp] theorem allowed_axis (k : ι) : (axis k).Allowed :=
  (isAxis_axis _).allowed

end Col

namespace SignedAxis

@[simp] theorem isAxis_col (i : SignedAxis ι) : i.col.IsAxis := ⟨i, rfl⟩

@[simp] theorem allowed_col (i : SignedAxis ι) : i.col.Allowed := i.isAxis_col.allowed

@[simp] theorem allowed_pair (i j : SignedAxis ι) : (i.pair j).Allowed := by
  by_cases h : i.idx = j.idx
  · rw [pair_eq_left h]; exact i.allowed_col
  · exact .inr ⟨i, j, h, rfl⟩

end SignedAxis

@[simp] theorem Col.allowed_pair (k l : ι) : (Col.pair k l).Allowed := by
  simpa using (SignedAxis.pos k).allowed_pair (.pos l)

@[simp] theorem Col.allowed_diff (k l : ι) : (Col.diff k l).Allowed := by
  simpa using (SignedAxis.pos k).allowed_pair (-SignedAxis.pos l)

/-- Coordinates of a grid (or an age profile). No PD requirement in this predicate. -/
structure ValidFrame (A : Herm ι ℚ) (v : α → Col ι) : Prop where
  allowed (i : α) : (v i).Allowed
  separated {i j : α} (hne : i ≠ j) : ¬(v i).Parallel (v j)
  diag [Nontrivial α] : A.IsDiag
  axis [Nontrivial α] (i : α) : (v i).IsAxis

namespace ValidFrame

variable {A : Herm ι ℚ} {v : α → Col ι}

theorem of_subsingleton [Subsingleton α] (h : ∀ i, (v i).Allowed) : ValidFrame A v where
  allowed := h
  separated h := (h (Subsingleton.elim ..)).elim
  diag := by
    intro
    obtain ⟨x, y, hxy⟩ := exists_pair_ne α
    exact (hxy (Subsingleton.elim ..)).elim
  axis _ := by
    obtain ⟨x, y, hxy⟩ := exists_pair_ne α
    exact (hxy (Subsingleton.elim ..)).elim

theorem single [Subsingleton α] {c : Col ι} (hc : c.Allowed) :
    ValidFrame A (fun _ : α => c) :=
  of_subsingleton fun _ => hc

theorem signed (hA : A.IsDiag) (i : α → SignedAxis ι)
    (hi : Function.Injective (fun j => (i j).idx)) :
    ValidFrame A (fun j => (i j).col) where
  allowed j := (i j).allowed_col
  separated h := by rwa [SignedAxis.parallel_col, hi.eq_iff]
  diag := by intro; exact hA
  axis j := (i j).isAxis_col

theorem axes (hA : A.IsDiag) (i : α ↪ ι) :
    ValidFrame A (fun j => Col.axis (i j)) := by
  simpa using signed hA (fun j => SignedAxis.pos (i j)) i.injective

theorem pad_iff {C : Herm κ ℚ} (e : ι ↪ κ) (hAC : A.IsDiag ↔ C.IsDiag) :
    ValidFrame C (fun i => (v i).pad e) ↔ ValidFrame A v := by
  constructor
  · intro h
    exact ⟨fun i => by simpa using h.allowed i, fun hne => by simpa using h.separated hne,
      by intro; exact hAC.mpr h.diag, fun i => by simpa using h.axis i⟩
  · intro h
    exact ⟨fun i => (h.allowed i).pad e, fun hne => by simpa using h.separated hne,
      by intro; exact hAC.mp h.diag, fun i => (h.axis i).pad e⟩

theorem comp (h : ValidFrame A v) {e : κ → α} (he : Function.Injective e) :
    ValidFrame A (fun i => v (e i)) where
  allowed i := h.allowed _
  separated hij := h.separated (he.ne hij)
  diag := by
    intro
    have : Nontrivial α := he.nontrivial
    exact h.diag
  axis i := by
    have : Nontrivial α := he.nontrivial
    exact h.axis _

theorem exists_signed [Nontrivial α] (h : ValidFrame A v) :
    ∃ i : α → SignedAxis ι, Function.Injective (fun j => (i j).idx) ∧
      v = fun j => (i j).col := by
  choose i hi using h.axis
  refine ⟨i, fun x y hxy => ?_, funext hi⟩
  by_contra ne
  apply h.separated ne
  rwa [hi, hi, SignedAxis.parallel_col]

end ValidFrame

end OAI.NumberTheory.BSD
