module
public import OAI.NumberTheory.BSD.RADCOM.QMat.Rank.Block
public import OAI.NumberTheory.BSD.RADCOM.HMat.Positive

/-!
# Rank and positivity of quaternion forms

* Pullback along a full-row frame X identifies forms (and their PSD cone)
  with those supported in its row space. Inverse via pullback along X.pinv.
* Domination up to a positive multiple is equivalent, on PSD, to row containment.
* PSD sums have row space the supremum of the row spaces.
-/

public section

namespace OAI.NumberTheory.BSD.RADCOM

open QMat

variable {ι κ η : Type}
variable {A B : HMat ι}

namespace HMat

theorem rowLE_iff_colLE : A.mat.RowLE B.mat ↔ A.mat.ColLE B.mat := by
  rw [← colLE_adj_adj, adj_mat, adj_mat]

theorem rowProj_eq_colProj (A : HMat ι) : A.mat.rowProj = A.mat.colProj := by
  rw [← rowProj_adj, adj_mat]

theorem disjoint_rowSpace_iff_colSpace :
    Disjoint A.mat.rowSpace B.mat.rowSpace ↔ Disjoint A.mat.colSpace B.mat.colSpace := by
  rw [← disjoint_colSpace_adj_adj, adj_mat, adj_mat]

theorem rank_add_eq :
    (A+B).mat.rank = A.mat.rank + B.mat.rank ↔ Disjoint A.mat.rowSpace B.mat.rowSpace := by
  rw [mat_add, QMat.rank_add_eq, ← disjoint_rowSpace_iff_colSpace, and_self]

theorem adj_pinv_mat (A : HMat ι) : A.mat.pinv.adj = A.mat.pinv := by
  rw [← pinv_adj, adj_mat]

theorem rowSpace_pinv_mat (A : HMat ι) : A.mat.pinv.rowSpace = A.mat.rowSpace := by
  rw [rowSpace_pinv, adj_mat]

section Pull

variable {X : QMat κ ι}

theorem pull_rowLE (A : HMat ι) (Y : QMat ι κ) : (A.pull Y).mat.RowLE Y := by simp

theorem rank_pull_le (A : HMat ι) (Y : QMat ι κ) : (A.pull Y).mat.rank ≤ A.mat.rank := by
  rw [mat_pull]
  exact (rank_mul_le_left ..).trans (rank_mul_le_right ..)

theorem pull_eq_of_mul_eq {Y Z : QMat ι κ} (h : A.mat * Y = A.mat * Z) :
    A.pull Y = A.pull Z := by
  have h' := congrArg QMat.adj h
  simp only [adj_mul, adj_mat] at h'
  rw [← mat_inj, mat_pull, mat_pull, h', QMat.mul_assoc, h, QMat.mul_assoc]

theorem pull_eq_self_of_mul_eq {Y : QMat ι ι} (h : A.mat * Y = A.mat) : A.pull Y = A := by
  have h' := congrArg QMat.adj h
  rw [adj_mul, adj_mat] at h'
  rw [← mat_inj, mat_pull, h', h]

theorem pull_rowProj (h : A.mat.RowLE X) : A.pull X.rowProj = A :=
  pull_eq_self_of_mul_eq h.mul_rowProj

theorem pull_rowProj_eq_self : A.pull X.rowProj = A ↔ A.mat.RowLE X :=
  ⟨fun he => rowLE_rowProj.mp (he ▸ pull_rowLE ..), pull_rowProj⟩

theorem pull_pinv_pull (h : A.mat.RowLE X) : (A.pull X.pinv).pull X = A := by
  rw [← pull_mul, pinv_mul_self, pull_rowProj h]

theorem rowLE_iff_exists_pull :
    A.mat.RowLE X ↔ ∃ C : HMat κ, A = C.pull X := by
  constructor
  · exact fun h => ⟨_, (pull_pinv_pull h).symm⟩
  · rintro ⟨_,rfl⟩; exact pull_rowLE ..

theorem pull_pinv_le_pull_pinv_iff (ha : A.mat.RowLE X) (hb : B.mat.RowLE X) :
    A.pull X.pinv ≤ B.pull X.pinv ↔ A ≤ B := by
  refine ⟨fun h => ?_, fun h => pull_mono _ h⟩
  rw [← pull_pinv_pull ha, ← pull_pinv_pull hb]
  exact pull_mono _ h

theorem pull_pinv_nonneg_iff (ha : A.mat.RowLE X) : 0 ≤ A.pull X.pinv ↔ 0 ≤ A := by
  rw [← pull_pinv_le_pull_pinv_iff (by simp) ha, zero_pull]

theorem rank_pull_pinv (h : A.mat.RowLE X) : (A.pull X.pinv).mat.rank = A.mat.rank :=
  le_antisymm (rank_pull_le ..) <| calc
    _ = ((A.pull X.pinv).pull X).mat.rank := by rw [pull_pinv_pull h]
    _ ≤ _ := rank_pull_le ..

end Pull
end HMat

namespace QMat

open HMat

variable {X : QMat ι κ}

theorem IsFullRow.pull_pinv (h : X.IsFullRow) (A : HMat ι) :
    (A.pull X).pull X.pinv = A := by
  have := h.finite
  rw [← pull_mul, h.mul_pinv_self, pull_one]

theorem IsFullRow.pull_injective (h : X.IsFullRow) :
    Function.Injective (fun A => HMat.pull A X) :=
  Function.LeftInverse.injective (g := fun A => HMat.pull A X.pinv) (h.pull_pinv)

theorem IsFullRow.pull_le_pull_iff (h : X.IsFullRow) :
    A.pull X ≤ B.pull X ↔ A ≤ B := by
  refine ⟨fun he => ?_, fun he => pull_mono _ he⟩
  rw [← h.pull_pinv A, ← h.pull_pinv B]
  exact pull_mono _ he

theorem IsFullRow.pull_nonneg_iff (h : X.IsFullRow) :
    0 ≤ A.pull X ↔ 0 ≤ A := by
  rw [← h.pull_le_pull_iff, zero_pull]

theorem IsFullRow.rank_pull (h : X.IsFullRow) (A : HMat ι) :
    (A.pull X).mat.rank = A.mat.rank := by
  rw [mat_pull, h.rank_mul, h.adj.rank_mul]

end QMat

namespace HMat

section PSD

variable {X : QMat ι κ}

theorem rowSpace_pull (ha : 0 ≤ A) (X : QMat ι κ) :
    (A.pull X).mat.rowSpace = (A.mat * X).rowSpace := by
  rw [rowSpace_eq_iff]
  constructor
  · rw [mat_pull, QMat.mul_assoc]; exact mul_rowLE ..
  · rw [rowLE_iff_kernel]
    intro v hv
    rwa [← quad_eq_zero (pull_nonneg ha X), pull_quad, quad_eq_zero ha, ← QMat.mul_assoc] at hv

theorem rank_pull (ha : 0 ≤ A) (X : QMat ι κ) : (A.pull X).mat.rank = (A.mat * X).rank :=
  rank_eq_of_rowSpace_eq (rowSpace_pull ha X)

theorem pull_eq_zero_iff (ha : 0 ≤ A) :
    A.pull X = 0 ↔ A.mat * X = 0 := by
  rw [← mat_inj, mat_zero, ← rank_eq_zero, rank_pull ha, rank_eq_zero]

theorem pull_rowLE_pull (hb : 0 ≤ B) (h : A.mat.RowLE B.mat) (X : QMat ι κ) :
    (A.pull X).mat.RowLE (B.pull X).mat := by
  rw [rowLE_iff_space_le, rowSpace_pull hb, ← rowLE_iff_space_le]
  rw [mat_pull, QMat.mul_assoc]
  exact (h.mul_right X).mul_left _

theorem posDef_pull_iff (ha : 0 ≤ A) :
    (A.pull X).PosDef ↔ (A.mat * X).IsFullCol := by
  rw [posDef_iff_nonneg_and_isFullCol, and_iff_right (pull_nonneg ha X),
    ← rowSpace_eq_top, rowSpace_pull ha, rowSpace_eq_top]

theorem PosDef.rowSpace_pull (ha : A.PosDef) (X : QMat ι κ) :
    (A.pull X).mat.rowSpace = X.rowSpace := by
  rw [HMat.rowSpace_pull ha.nonneg, rowSpace_mul_of_isFullCol
    (posDef_iff_nonneg_and_isFullCol.mp ha).2]

theorem posDef_select_iff (ha : 0 ≤ A) [Finite κ] (f : κ → ι) :
    (A.select f).PosDef ↔ (QMat.select f * A.mat).IsFullRow := by
  rw [← isFullCol_adj, adj_mul, adj_mat, ← posDef_pull_iff ha, pull_adj]
  rfl

theorem posDefOn_iff_isFullRow (ha : 0 ≤ A) {s : Finset ι} :
    A.PosDefOn s ↔ (pick s * A.mat).IsFullRow := by
  rw [← posDef_restr_iff]
  exact posDef_select_iff ha _

end PSD

variable {X : QMat κ ι}

/-- Positive definite compression to any row basis. In fact it suffices that
the independent rows lie in (rather than span) the row space. -/
theorem posDef_pull_pinv (ha : 0 ≤ A) (hx : X.IsFullRow) (h : X.RowLE A.mat) :
    (A.pull X.pinv).PosDef := by
  have := hx.finite
  rw [posDef_pull_iff ha]
  exact (h.mul_right X.pinv).isFullCol (by rw [hx.mul_pinv_self]; simp)

theorem posDef_pull_pinv_iff (hx : X.IsFullRow) (h : A.mat.RowLE X) :
    (A.pull X.pinv).PosDef ↔ 0 ≤ A ∧ A.mat.rowSpace = X.rowSpace := by
  constructor
  · intro hp
    exact ⟨(pull_pinv_nonneg_iff h).mp hp.nonneg, by
      rw [← pull_pinv_pull h]; exact hp.rowSpace_pull X⟩
  · rintro ⟨ha,he⟩
    exact posDef_pull_pinv ha hx (rowSpace_eq_iff.mp he).2


theorem posDefOn_iff_rowSpace {s : Finset ι} (h : A.On s) :
    A.PosDefOn s ↔ 0 ≤ A ∧ A.mat.rowSpace = (pick s).rowSpace := by
  rw [← posDef_pull_pinv_iff (isFullRow_pick s) (rowLE_pick.mpr h.cols),
    pinv_of_mul_adj _ (by simp), pull_adj, ← posDef_restr_iff]
  rfl

section Order

theorem rowLE_of_le (ha : 0 ≤ A) (h : A ≤ B) : A.mat.RowLE B.mat := by
  rw [rowLE_iff_kernel]
  intro v hv
  rw [← quad_eq_zero (ha.trans h)] at hv
  rw [← quad_eq_zero ha]
  exact le_antisymm ((quad_le h v).trans_eq hv) (quad_nonneg ha v)

theorem rank_mono (ha : 0 ≤ A) (h : A ≤ B) : A.mat.rank ≤ B.mat.rank :=
  (rowLE_of_le ha h).rank_le

theorem rowLE_of_between {C : HMat ι} (ha : A.mat.RowLE X) (hb : B.mat.RowLE X)
    (h₁ : A ≤ C) (h₂ : C ≤ B) : C.mat.RowLE X := by
  have h := rowLE_of_le (sub_nonneg.mpr h₁) (sub_le_sub h₂ (le_refl A))
  rw [mat_sub, mat_sub] at h
  simpa using (h.trans (hb.sub ha)).add ha

theorem rowLE_of_le_smul (ha : 0 ≤ A) {c : ℝ} (h : A ≤ c • B) : A.mat.RowLE B.mat :=
  (rowLE_of_le ha h).trans ((RowLE.refl _).smul c)

theorem on_of_rowLE (h : A.mat.RowLE B.mat) {s} (hb : B.On s) : A.On s :=
  on_of_cols (h.cols hb.cols)

theorem exists_le_smul_of_rowLE (hb : 0 ≤ B) (h : A.mat.RowLE B.mat) :
    ∃ c : ℝ, 0 < c ∧ A ≤ c • B := by
  obtain ⟨s,hx,hbx⟩ := B.mat.exists_row_basis
  let X := pick s * B.mat
  have hp : (B.pull X.pinv).PosDef := posDef_pull_pinv hb hx (mul_rowLE ..)
  obtain ⟨c,hc,hle⟩ := hp.exists_le_smul (A.pull X.pinv)
  refine ⟨c,hc,?_⟩
  rw [← pull_pinv_le_pull_pinv_iff (h.trans hbx) (show (c • B).mat.RowLE X from hbx.smul c),
    smul_pull]
  exact hle

theorem exists_le_rat_smul_of_rowLE (hb : 0 ≤ B) (h : A.mat.RowLE B.mat) :
    ∃ c : ℚ, 0 < c ∧ A ≤ c • B := by
  obtain ⟨c,hc,hc'⟩ := exists_le_smul_of_rowLE hb h
  obtain ⟨q,hq⟩ := exists_rat_gt c
  refine ⟨q, by exact_mod_cast hc.trans hq, hc'.trans ?_⟩
  simpa only [Rat.cast_smul_eq_qsmul] using smul_le_smul_of_nonneg_right hq.le hb

theorem rowLE_iff_exists_le_smul (ha : 0 ≤ A) (hb : 0 ≤ B) :
    A.mat.RowLE B.mat ↔ ∃ c : ℝ, 0 < c ∧ A ≤ c • B :=
  ⟨exists_le_smul_of_rowLE hb, fun ⟨_,_,h⟩ => rowLE_of_le_smul ha h⟩

theorem rowLE_iff_exists_bounds (hb : 0 ≤ B) :
    A.mat.RowLE B.mat ↔ ∃ c : ℝ, 0 < c ∧ -(c • B) ≤ A ∧ A ≤ c • B := by
  constructor
  · intro h
    obtain ⟨x,hx,hx'⟩ := exists_le_smul_of_rowLE hb h
    obtain ⟨y,_,hy'⟩ := exists_le_smul_of_rowLE hb (show (-A).mat.RowLE B.mat from h.neg)
    refine ⟨max x y, hx.trans_le (le_max_left ..), neg_le.mp (hy'.trans ?_), hx'.trans ?_⟩
    · exact smul_le_smul_of_nonneg_right (le_max_right ..) hb
    · exact smul_le_smul_of_nonneg_right (le_max_left ..) hb
  · rintro ⟨c,_,h₁,h₂⟩
    have h : (c • B).mat.RowLE B.mat := (RowLE.refl _).smul c
    exact rowLE_of_between (by rw [mat_neg]; exact h.neg) h h₁ h₂

theorem exists_smul_le_of_rowLE (hb : 0 ≤ B) (h : A.mat.RowLE B.mat) :
    ∃ c : ℝ, 0 < c ∧ c • A ≤ B := by
  obtain ⟨x,hx,hx'⟩ := exists_le_smul_of_rowLE hb h
  exact ⟨x⁻¹, inv_pos.mpr hx, (inv_smul_le_iff_of_pos hx).mpr hx'⟩

theorem exists_rat_smul_le_of_rowLE (hb : 0 ≤ B) (h : A.mat.RowLE B.mat) :
    ∃ c : ℚ, 0 < c ∧ c • A ≤ B := by
  obtain ⟨x,hx,hx'⟩ := exists_le_rat_smul_of_rowLE hb h
  exact ⟨x⁻¹, inv_pos.mpr hx, (inv_smul_le_iff_of_pos hx).mpr hx'⟩

end Order

section Sum

theorem rowLE_add_left (ha : 0 ≤ A) (hb : 0 ≤ B) : A.mat.RowLE (A+B).mat :=
  rowLE_of_le ha (le_add_of_nonneg_right hb)

theorem rowLE_add_right (ha : 0 ≤ A) (hb : 0 ≤ B) : B.mat.RowLE (A+B).mat :=
  rowLE_of_le hb (le_add_of_nonneg_left ha)

theorem rowSpace_add (ha : 0 ≤ A) (hb : 0 ≤ B) :
    (A+B).mat.rowSpace = A.mat.rowSpace ⊔ B.mat.rowSpace :=
  le_antisymm (QMat.rowSpace_add_le ..)
    (sup_le (rowLE_add_left ha hb).space_le (rowLE_add_right ha hb).space_le)

theorem add_rowLE_iff (ha : 0 ≤ A) (hb : 0 ≤ B) :
    (A+B).mat.RowLE X ↔ A.mat.RowLE X ∧ B.mat.RowLE X := by
  simp only [rowLE_iff_space_le, rowSpace_add ha hb, sup_le_iff]

theorem rowLE_add_iff (ha : 0 ≤ A) (hb : 0 ≤ B) :
    X.RowLE (A+B).mat ↔ ∃ Y Z : QMat κ ι, Y.RowLE A.mat ∧ Z.RowLE B.mat ∧ X = Y + Z := by
  rw [rowLE_iff_space_le, rowSpace_add ha hb, ← rowSpace_vcat,
    ← rowLE_iff_space_le, rowLE_vcat_iff_add]

/-- Explicit split, preserving entry division rings. -/
theorem rowLE_add_split (h : X.RowLE (A+B).mat) :
    X * (A+B).mat.pinv * A.mat + X * (A+B).mat.pinv * B.mat = X := by
  rw [← QMat.mul_add, ← mat_add, h.factor]

theorem rank_add_eq_left (ha : 0 ≤ A) (hb : 0 ≤ B) :
    (A+B).mat.rank = A.mat.rank ↔ B.mat.RowLE A.mat := by
  have he : (A+B).mat.rowSpace = (vcat A.mat B.mat).rowSpace := by
    rw [rowSpace_add ha hb, rowSpace_vcat]
  rw [rank_eq_of_rowSpace_eq he, rank_vcat_eq_left]

variable {α : Type*} {s : Finset α} {f : α → HMat ι}

theorem rowLE_sum (h : ∀ i ∈ s, 0 ≤ f i) {i : α} (hi : i ∈ s) :
    (f i).mat.RowLE (∑ i ∈ s, f i).mat :=
  rowLE_of_le (h _ hi) (Finset.single_le_sum h hi)

theorem rowSpace_sum (h : ∀ i ∈ s, 0 ≤ f i) :
    (∑ i ∈ s, f i).mat.rowSpace = ⨆ i ∈ s, (f i).mat.rowSpace := by
  classical
  induction s using Finset.induction_on with
  | empty => simp
  | @insert i s hi ih =>
    rw [Finset.forall_mem_insert] at h
    rw [Finset.sum_insert hi, rowSpace_add h.1 (Finset.sum_nonneg h.2), ih h.2, Finset.iSup_insert]

theorem sum_rowLE_iff (h : ∀ i ∈ s, 0 ≤ f i) :
    (∑ i ∈ s, f i).mat.RowLE X ↔ ∀ i ∈ s, (f i).mat.RowLE X := by
  simp only [rowLE_iff_space_le, rowSpace_sum h, iSup_le_iff]

theorem rowLE_sum_iff (h : ∀ i ∈ s, 0 ≤ f i) :
    X.RowLE (∑ i ∈ s, f i).mat ↔
      ∃ Y : α → QMat κ ι, (∀ i ∈ s, (Y i).RowLE (f i).mat) ∧ X = ∑ i ∈ s, Y i := by
  constructor
  · rintro ⟨T,rfl⟩
    exact ⟨fun i => T * (f i).mat, fun _ _ => mul_rowLE .., by rw [mat_sum, QMat.mul_sum]⟩
  · rintro ⟨Y,hY,rfl⟩
    exact sum_rowLE fun i hi => (hY i hi).trans (rowLE_sum h hi)

end Sum

end HMat
end OAI.NumberTheory.BSD.RADCOM
