module
public import OAI.NumberTheory.BSD.RADCOM.HMat.LDL
import OAI.NumberTheory.BSD.RADCOM.HMat.Tactic

/-!
# Positive cone: trace, duality and compact intervals
-/

@[expose] public noncomputable section

namespace OAI.NumberTheory.BSD.RADCOM
open scoped Quaternion


namespace HMat

open scoped RealInnerProductSpace
variable {ι κ : Type} {A B C : HMat ι} {s : Finset ι}

section Trace

theorem tr_pull (A : HMat ι) (X : QMat ι κ) :
    (A.pull X).tr = ⟪A, X.cov⟫ := by
  rw [tr, mat_pull, QMat.mul_assoc, QMat.tr_mul_comm, QMat.mul_assoc, inner_eq_tr, mat_cov]

theorem tr_push (A : HMat ι) (X : QMat κ ι) :
    (A.push X).tr = ⟪A, X.sq⟫ := by
  rw [← pull_adj, tr_pull, QMat.cov_adj]

theorem norm_le_tr (h : 0 ≤ A) : ‖A‖ ≤ A.tr := by
  obtain ⟨X, rfl⟩ := exists_sq h
  rw [tr_sq, ← norm_mat, mat_sq, pow_two]
  simpa using QMat.norm_mul_le X.adj X

theorem tr_eq_zero (h : 0 ≤ A) : A.tr = 0 ↔ A = 0 := by
  refine ⟨fun e => norm_le_zero_iff.mp ((norm_le_tr h).trans e.le), ?_⟩
  rintro rfl
  exact tr_zero

theorem eq_of_le_of_tr_ge (h : A ≤ B) (ht : B.tr ≤ A.tr) : A = B :=
  (sub_eq_zero.mp ((tr_eq_zero (sub_nonneg.mpr h)).mp (by
    rw [tr_sub, le_antisymm ht (tr_mono h), sub_self]))).symm

theorem tr_strictMono : StrictMono (tr : HMat ι → ℝ) :=
  fun _ _ h => lt_of_not_ge fun ht => h.ne (eq_of_le_of_tr_ge h.le ht)

theorem inner_nonneg (ha : 0 ≤ A) (hb : 0 ≤ B) : 0 ≤ ⟪A, B⟫ := by
  obtain ⟨X, rfl⟩ := exists_sq hb
  rw [← tr_push]
  exact tr_nonneg (push_nonneg ha _)

theorem inner_mono_right (ha : 0 ≤ A) (h : B ≤ C) : ⟪A, B⟫ ≤ ⟪A, C⟫ := by
  rw [← sub_nonneg, ← inner_sub_right]
  exact inner_nonneg ha (sub_nonneg.mpr h)

theorem inner_mono_left (ha : 0 ≤ A) (h : B ≤ C) : ⟪B, A⟫ ≤ ⟪C, A⟫ := by
  rw [← sub_nonneg, ← inner_sub_left]
  exact inner_nonneg (sub_nonneg.mpr h) ha

theorem nonneg_iff_inner : 0 ≤ A ↔ ∀ B : HMat ι, 0 ≤ B → 0 ≤ ⟪A, B⟫ := by
  refine ⟨fun h _ => inner_nonneg h, fun h => nonneg_iff.mpr fun x => ?_⟩
  rw [← inner_cov]
  exact h _ x.cov_nonneg

theorem norm_mono (ha : 0 ≤ A) (h : A ≤ B) : ‖A‖ ≤ ‖B‖ := by
  rw [← sq_le_sq₀ (norm_nonneg _) (norm_nonneg _)]
  simp only [← real_inner_self_eq_norm_sq]
  exact (inner_mono_right ha h).trans (inner_mono_left (ha.trans h) h)

theorem norm_le_of_between (hl : -B ≤ A) (hu : A ≤ B) : ‖A‖ ≤ ‖B‖ := by
  rw [← sq_le_sq₀ (norm_nonneg _) (norm_nonneg _)]
  have h := inner_nonneg (sub_nonneg.mpr hu) (sub_nonneg.mpr hl)
  rw [sub_neg_eq_add, inner_sub_left, inner_add_right, inner_add_right,
    real_inner_comm B A, real_inner_self_eq_norm_sq, real_inner_self_eq_norm_sq] at h
  linarith

theorem pull_eq_zero (ha : 0 ≤ A) (X : QMat ι κ) :
    A.pull X = 0 ↔ A.mat * X = 0 := by
  constructor
  · obtain ⟨Y, rfl⟩ := exists_sq ha
    rw [← QMat.sq_mul, QMat.sq_eq_zero, mat_sq]
    intro h
    rw [QMat.mul_assoc, h, QMat.mul_zero]
  · intro h
    apply ext
    rw [mat_pull, QMat.mul_assoc, h, QMat.mul_zero, mat_zero]

theorem inner_eq_zero (ha : 0 ≤ A) (hb : 0 ≤ B) :
    ⟪A, B⟫ = 0 ↔ A.mat * B.mat = 0 := by
  constructor
  · obtain ⟨X, rfl⟩ := exists_sq hb
    rw [← tr_push, ← pull_adj, tr_eq_zero (pull_nonneg ha _), pull_eq_zero ha]
    intro h
    rw [mat_sq, ← QMat.mul_assoc, h, QMat.zero_mul]
  · intro h
    rw [inner_eq_tr, h, QMat.tr_zero]

theorem On.inner_diagId (ha : A.On s) : ⟪A, diagId s⟫ = A.tr := by
  rw [inner_eq_tr, mat_diagId, ha.cols.mul_diagId]; rfl

theorem sq_le_diagId_of_mul_adj [Finite κ] {X : QMat κ ι} (hx : X * X.adj = 1)
    (hs : X.Cols s) : X.sq ≤ diagId s := by
  rw [← sub_nonneg]
  have e : diagId s - X.sq = (QMat.diagId s - X.adj * X).sq := by
    hmat [QMat.adj_diagId s, (QMat.cols_diagId s).mul_diagId, hx, hs.mul_diagId]
  rw [e]
  exact QMat.sq_nonneg _

theorem tr_push_le [Finite κ] (ha : 0 ≤ A) {X : QMat κ ι} (hx : X * X.adj = 1) :
    (A.push X).tr ≤ A.tr := by
  obtain ⟨s, ha', hx'⟩ := (A.eventually_on.and X.eventually_cols).exists
  rw [tr_push, ← ha'.inner_diagId]
  exact inner_mono_right ha (sq_le_diagId_of_mul_adj hx hx')

theorem tr_le_push [Finite κ] (ha : A ≤ 0) {X : QMat κ ι} (hx : X * X.adj = 1) :
    A.tr ≤ (A.push X).tr := by
  simpa using tr_push_le (neg_nonneg.mpr ha) hx

theorem tr_select_le [Finite κ] (ha : 0 ≤ A) {f : κ → ι} (hf : Function.Injective f) :
    (A.select f).tr ≤ A.tr :=
  tr_push_le ha (QMat.select_mul_adj hf)

theorem tr_restr_le (ha : 0 ≤ A) (s : Finset ι) : (A.restr s).tr ≤ A.tr :=
  tr_select_le ha Subtype.val_injective

end Trace

section Compact

theorem On.of_between (ha : A.On s) (hc : C.On s) (hl : A ≤ B) (hu : B ≤ C) :
    B.On s := by
  have h := (hc.sub ha).of_le (sub_nonneg.mpr hl) (sub_le_sub_right hu A)
  simpa using h.add ha

theorem isCompact_on_norm_le (s : Finset ι) (c : ℝ) :
    IsCompact {A : HMat ι | A.On s ∧ ‖A‖ ≤ c} := by
  have h := (isCompact_closedBall (0 : HMat s) c).image (pullL (QMat.pick s)).continuous
  refine h.of_isClosed_subset ((isClosed_on s).inter (isClosed_le continuous_norm
    continuous_const)) ?_
  rintro A ⟨ha, hc⟩
  exact ⟨A.restr s, by simpa [ha.norm_restr], ha.restr_pull_pick⟩

instance : CompactIccSpace (HMat ι) where
  isCompact_Icc {A B} := by
    obtain ⟨s, ha, hb⟩ := (A.eventually_on.and B.eventually_on).exists
    refine (isCompact_on_norm_le s (‖B-A‖ + ‖A‖)).of_isClosed_subset isClosed_Icc ?_
    rintro C ⟨hl, hu⟩
    refine ⟨ha.of_between hb hl hu, (norm_le_norm_sub_add C A).trans ?_⟩
    exact add_le_add_left (norm_mono (sub_nonneg.mpr hl) (sub_le_sub_right hu A)) _

theorem isCompact_nonneg_tr_le [Finite ι] (c : ℝ) :
    IsCompact {A : HMat ι | 0 ≤ A ∧ A.tr ≤ c} :=
  (isCompact_closedBall 0 c).of_isClosed_subset
    (isClosed_Ici.inter (isClosed_le continuous_tr continuous_const))
    (by rintro A ⟨ha, hc⟩; simpa using (norm_le_tr ha).trans hc)

end Compact

end HMat
end OAI.NumberTheory.BSD.RADCOM
