module
public import OAI.NumberTheory.BSD.RADCOM.HMat.Span
public import OAI.NumberTheory.BSD.RADCOM.HMat.Block
public import OAI.NumberTheory.BSD.RADCOM.HMat.Ren.Defs
import OAI.NumberTheory.BSD.RADCOM.HMat.Ren.Det
import OAI.NumberTheory.BSD.RADCOM.HMat.DetBlock

/-!
# Rank-one updates on a finite support
-/

public noncomputable section

namespace OAI.NumberTheory.BSD.RADCOM.HMat

variable {ι : Type} {s : Finset ι} {A B : HMat ι} {v : QRow ι} {r : ℝ}

lemma PosDefOn.span_nonneg (ha : A.PosDefOn s) (v : QRow ι) :
    0 ≤ A.span s v := by
  rw [span]
  exact inv_nonneg.mpr (quad_nonneg ha.restr.inv.nonneg _)

lemma PosDefOn.span_pos (ha : A.PosDefOn s) (hv : v.Cols s) (hne : v ≠ 0) :
    0 < A.span s v := by
  rw [span]
  apply inv_pos.mpr
  apply ha.restr.inv
  intro h
  apply hne
  rw [← v.adj_adj, ← hv.adj.diagId_mul, ← QMat.adj_mul_pick, QMat.mul_assoc, h]
  simp

private lemma span_weight (A : HMat ι) (s : Finset ι) (v : QRow ι) (r : ℝ) :
    1 + -r * (A.restr s)⁻¹.quad (QMat.pick s * v.adj) = 1 - r / A.span s v := by
  rw [span, div_eq_mul_inv, inv_inv, neg_mul, sub_eq_add_neg]

private lemma restr_sub (A : HMat ι) (s : Finset ι) (v : QRow ι) (r : ℝ) :
    (A - r • v.sq).restr s = A.restr s + -r • (QMat.pick s * v.adj).cov := by
  rw [sub_restr, smul_restr, neg_smul, sub_eq_add_neg]
  suffices v.sq.restr s = (QMat.pick s * v.adj).cov by rw [this]
  rw [restr_eq]
  apply ext
  simp [QMat.mul_assoc]

namespace PosDefOn

lemma detP_restr_sub (ha : A.PosDefOn s) (v : QRow ι) (r : ℝ) :
    ((A - r • v.sq).restr s).detP = (A.restr s).detP * max (1 - r / A.span s v) 0 := by
  rw [restr_sub, detP_update ha.restr, span_weight]

lemma detP_restr_sub_rat (ha : A.PosDefOn s) (v : QRow ι) (r : ℚ) :
    ((A - r • v.sq).restr s).detP = (A.restr s).detP * max (1 - r / A.span s v) 0 := by
  rw [← Rat.cast_smul_eq_qsmul ℝ, ha.detP_restr_sub]

lemma posDefOn_sub_iff (ha : A.PosDefOn s) (hv : v.Cols s) (hne : v ≠ 0) :
    (A - r • v.sq).PosDefOn s ↔ r < A.span s v := by
  rw [← posDef_restr_iff, restr_sub, posDef_update_iff ha.restr, span_weight, sub_pos,
    div_lt_one (ha.span_pos hv hne)]

lemma posDefOn_sub_rat_iff (ha : A.PosDefOn s) (hv : v.Cols s) (hne : v ≠ 0) {r : ℚ} :
    (A - r • v.sq).PosDefOn s ↔ (r : ℝ) < A.span s v := by
  rw [← Rat.cast_smul_eq_qsmul ℝ, ha.posDefOn_sub_iff hv hne]

lemma nonneg_restr_sub_iff (ha : A.PosDefOn s) (hv : v.Cols s) (hne : v ≠ 0) :
    0 ≤ (A - r • v.sq).restr s ↔ r ≤ A.span s v := by
  rw [restr_sub, nonneg_update_iff ha.restr, span_weight, sub_nonneg,
    div_le_one (ha.span_pos hv hne)]

lemma nonneg_sub_iff (ha : A.PosDefOn s) (ha' : A.On s) (hv : v.Cols s) (hne : v ≠ 0) :
    0 ≤ A - r • v.sq ↔ r ≤ A.span s v := by
  rw [← (ha'.sub (hv.sq.smul r)).restr_nonneg_iff, ha.nonneg_restr_sub_iff hv hne]

lemma nonneg_sub_rat_iff (ha : A.PosDefOn s) (ha' : A.On s) (hv : v.Cols s) (hne : v ≠ 0)
    {r : ℚ} :
    0 ≤ A - r • v.sq ↔ (r : ℝ) ≤ A.span s v := by
  rw [← Rat.cast_smul_eq_qsmul ℝ, ha.nonneg_sub_iff ha' hv hne]

lemma smul_span_le (ha : A.PosDefOn s) (ha' : A.On s) (hv : v.Cols s) :
    A.span s v • v.sq ≤ A := by
  by_cases h : v = 0
  · rw [h, span_zero, zero_smul]
    exact ha.nonneg ha'
  rw [← sub_nonneg, ha.nonneg_sub_iff ha' hv h]

lemma span_le_span (ha : A.PosDefOn s) (h : A ≤ B) (v : QRow ι) :
    A.span s v ≤ B.span s v := by
  rw [span, span]
  by_cases hv : QMat.pick s * v.adj = 0
  · simp [hv]
  rw [inv_le_inv₀ (ha.restr.inv hv) ((ha.of_le h).restr.inv hv)]
  exact quad_le (ha.restr.inv_anti (restr_mono s h)) _

lemma span_sub (ha : A.PosDefOn s) (hv : v.Cols s) (hne : v ≠ 0) (hr : r < A.span s v) :
    (A - r • v.sq).span s v = A.span s v - r := by
  have hb := (ha.posDefOn_sub_iff hv hne).2 hr
  apply eq_of_forall_lt_iff
  intro x
  rw [← hb.posDefOn_sub_iff hv hne, sub_sub, ← add_smul, ha.posDefOn_sub_iff hv hne,
    add_comm, lt_sub_iff_add_lt]

lemma span_sub_rat (ha : A.PosDefOn s) (hv : v.Cols s) (hne : v ≠ 0)
    {r : ℚ} (hr : (r : ℝ) < A.span s v) :
    (A - r • v.sq).span s v = A.span s v - r := by
  rw [← Rat.cast_smul_eq_qsmul ℝ, ha.span_sub hv hne hr]

end PosDefOn

lemma span_smul (A : HMat ι) (s : Finset ι) (r : ℝ) (v : QRow ι) :
    A.span s (r • v) = A.span s v / r ^ 2 := by
  rw [span, span, QMat.adj_smul, QMat.mul_smul, quad_smul, mul_inv_rev, div_eq_mul_inv]

lemma span_rat_smul (A : HMat ι) (s : Finset ι) (r : ℚ) (v : QRow ι) :
    A.span s (r • v) = A.span s v / (r : ℝ) ^ 2 := by
  rw [← Rat.cast_smul_eq_qsmul ℝ, span_smul]

lemma span_nsmul (A : HMat ι) (s : Finset ι) (n : ℕ) (v : QRow ι) :
    A.span s (n • v) = A.span s v / (n : ℝ) ^ 2 := by
  rw [← Nat.cast_smul_eq_nsmul ℝ, span_smul]

@[simp] lemma span_neg (A : HMat ι) (s : Finset ι) (v : QRow ι) :
    A.span s (-v) = A.span s v := by
  simpa using A.span_smul s (-1) v

lemma _root_.OAI.NumberTheory.BSD.RADCOM.QMat.inv_smul [Finite ι] (r : ℝ) (A : QMat ι ι) :
    (r • A)⁻¹ = r⁻¹ • A⁻¹ := by
  by_cases hr : r = 0
  · simp only [hr, inv_zero, zero_smul]
    exact Ring.inverse_zero _
  have he : r • A = (r • (1 : QMat ι ι)) * A := by simp
  have hm : (r • (1 : QMat ι ι)) * (r⁻¹ • (1 : QMat ι ι)) = 1 := by
    simp [smul_smul, hr]
  have hd : ((r • (1 : QMat ι ι)) * A)⁻¹ = A⁻¹ * (r • (1 : QMat ι ι))⁻¹ :=
    Ring.inverse_mul (.inl (QMat.isUnit_of_mul_eq_one hm))
  rw [he, hd, QMat.inv_eq_of_mul_eq_one hm, QMat.mul_smul, QMat.mul_one]

lemma inv_smul [Finite ι] (r : ℝ) (A : HMat ι) :
    (r • A)⁻¹ = r⁻¹ • A⁻¹ := ext (QMat.inv_smul ..)

lemma smul_span (r : ℝ) (A : HMat ι) (s : Finset ι) (v : QRow ι) :
    (r • A).span s v = r * A.span s v := by
  rw [span, span, smul_restr, inv_smul, smul_quad, mul_inv, inv_inv]

lemma rat_smul_span (r : ℚ) (A : HMat ι) (s : Finset ι) (v : QRow ι) :
    (r • A).span s v = r * A.span s v := by
  rw [← Rat.cast_smul_eq_qsmul ℝ, smul_span]

lemma span_congr (h : A.restr s = B.restr s) (v : QRow ι) :
    A.span s v = B.span s v := by
  rw [span, span, h]


lemma _root_.OAI.NumberTheory.BSD.RADCOM.QMat.pick_mul_unitCol {i : ι} (hi : i ∈ s) :
    QMat.pick s * QMat.unitCol i = QMat.unitCol (⟨i, hi⟩ : s) := by
  classical
  apply QMat.ext
  intro j k
  simp only [QMat.pick_mul_apply, QMat.unitCol_apply, Subtype.ext_iff]

lemma span_unitRow (A : HMat ι) {i : ι} (hi : i ∈ s) :
    A.span s (.unitRow i) = ((A.restr s)⁻¹.diagonal ⟨i, hi⟩)⁻¹ := by
  rw [span, QMat.adj_unitRow, QMat.pick_mul_unitCol hi, quad_unitCol]

lemma PosDefOn.span_unitRow (ha : A.PosDefOn s) {i : ι}
    (hd : ∀ ⦃j⦄, j ≠ i → A j i = 0) (hi : i ∈ s) :
    A.span s (.unitRow i) = A.diagonal i := by
  classical
  let p : s := ⟨i, hi⟩
  have col : (A.restr s).mat * QMat.unitCol p = A.diagonal i • QMat.unitCol p := by
    apply QMat.ext
    intro j k
    rw [QMat.mul_unitCol_apply, restr_apply, QMat.smul_apply, QMat.unitCol_apply]
    by_cases h : j = p
    · subst j
      simp [p, Algebra.smul_def]
    · rw [ite_eq_right h, smul_zero]
      exact hd (fun he => h (Subtype.ext he))
  have col' := congrArg (fun x : QCol s => (A.restr s)⁻¹.mat * x) col
  rw [← QMat.mul_assoc, ha.restr.inv_mul, QMat.one_mul, QMat.mul_smul] at col'
  have one := congrArg (fun x : QCol s => (x p ()).re) col'
  change (QMat.unitCol p p ()).re = _ at one
  simp only [QMat.unitCol_apply, ite_true, QMat.smul_apply, QMat.mul_unitCol_apply] at one
  rw [HMat.span_unitRow _ hi]
  apply inv_eq_of_mul_eq_one_left
  exact one.symm

end OAI.NumberTheory.BSD.RADCOM.HMat

/-! ## Restricting a sum on disjoint supports -/

namespace OAI.NumberTheory.BSD.RADCOM.HMat.On

variable {ι : Type} {s t : Finset ι} {A B : HMat ι}

theorem restr_eq_zero (ha : A.On s) (h : Disjoint s t) :
    A.restr t = 0 := by
  apply ext_apply
  intro i j
  rw [restr_apply, ha.rows.eq_zero (Finset.disjoint_left.mp h.symm i.property)]
  rfl

theorem restr_add_left (ha : A.On s) (h : Disjoint s t) (B : HMat ι) :
    (A + B).restr t = B.restr t := by
  rw [add_restr, ha.restr_eq_zero h, zero_add]

theorem restr_add_right (hb : B.On t) (h : Disjoint s t) (A : HMat ι) :
    (A + B).restr s = A.restr s := by
  rw [add_restr, hb.restr_eq_zero h.symm, add_zero]

variable [DecidableEq ι]

theorem select_restr_add_union (ha : A.On s) (hb : B.On t) (h : Disjoint s t) :
    ((A+B).restr (s ∪ t)).select (Equiv.Finset.union s t h) =
      (A.restr s).block 0 (B.restr t) := by
  have l (i : s) : (i : ι) ∉ t := Finset.disjoint_left.mp h i.property
  have r (i : t) : (i : ι) ∉ s := Finset.disjoint_left.mp h.symm i.property
  apply ext_apply
  rintro (i | i) (j | j) <;>
    rw [select_apply, restr_apply, mat_add, QMat.add_apply, mat_block, QMat.adj_zero]
  · rw [Equiv.Finset.union_inl, Equiv.Finset.union_inl, QMat.block_inl_inl, restr_apply]
    simp only [hb.rows.eq_zero (l i), add_zero]
  · rw [Equiv.Finset.union_inl, Equiv.Finset.union_inr, QMat.block_inl_inr]
    simp only [ha.cols.eq_zero (r j), hb.rows.eq_zero (l i), add_zero, QMat.zero_apply]
  · rw [Equiv.Finset.union_inr, Equiv.Finset.union_inl, QMat.block_inr_inl]
    simp only [ha.rows.eq_zero (r i), hb.cols.eq_zero (l j), add_zero, QMat.zero_apply]
  · rw [Equiv.Finset.union_inr, Equiv.Finset.union_inr, QMat.block_inr_inr, restr_apply]
    simp only [ha.rows.eq_zero (r i), zero_add]

theorem det_restr_add_union (ha : A.On s) (hb : B.On t) (h : Disjoint s t) :
    ((A+B).restr (s ∪ t)).det = (A.restr s).det * (B.restr t).det := by
  rw [← det_select _ (Equiv.Finset.union s t h), ha.select_restr_add_union hb h, det_block_diag]

theorem detP_restr_add_union (ha : A.On s) (hb : B.On t) (h : Disjoint s t) :
    ((A+B).restr (s ∪ t)).detP = (A.restr s).detP * (B.restr t).detP := by
  rw [← detP_select _ (Equiv.Finset.union s t h),
    ha.select_restr_add_union hb h, detP_block_diag]

theorem posDefOn_add_union (ha : A.On s) (hb : B.On t) (h : Disjoint s t) :
    (A+B).PosDefOn (s ∪ t) ↔ A.PosDefOn s ∧ B.PosDefOn t := by
  rw [← posDef_restr_iff, ← detP_pos, ha.detP_restr_add_union hb h, mul_pos_iff, detP_pos,
    detP_pos, posDef_restr_iff, posDef_restr_iff,
    or_iff_left (fun hn => not_lt.mpr (detP_nonneg _) hn.1)]

end OAI.NumberTheory.BSD.RADCOM.HMat.On

namespace OAI.NumberTheory.BSD.RADCOM.HMat

variable {ι : Type} [DecidableEq ι] {s t : Finset ι} {A B : HMat ι} {v : QRow ι}

lemma PosDefOn.span_add_union (ha : A.PosDefOn s) (hb : B.PosDefOn t)
    (ha' : A.On s) (hb' : B.On t) (h : Disjoint s t) (hv : v.Cols s) :
    (A+B).span (s ∪ t) v = A.span s v := by
  by_cases hne : v = 0
  · simp [hne]
  have hc := (ha'.posDefOn_add_union hb' h).2 ⟨ha, hb⟩
  apply eq_of_forall_lt_iff
  intro r
  rw [← hc.posDefOn_sub_iff (hv.mono Finset.subset_union_left) hne, add_sub_right_comm,
    (ha'.sub (hv.sq.smul r)).posDefOn_add_union hb' h, and_iff_left hb,
    ha.posDefOn_sub_iff hv hne]

end OAI.NumberTheory.BSD.RADCOM.HMat

/-! ## Renaming -/

namespace OAI.NumberTheory.BSD.RADCOM.HMat

variable {ι κ : Type} {A : HMat ι} {s : Finset ι} {B : HMat κ} {t : Finset κ} {f : ι → κ}
  {v : QRow ι} {w : QRow κ}

theorem span_of_bijOn (hf : Set.BijOn f s t)
    (h : ∀ i ∈ s, ∀ j ∈ s, B (f i) (f j) = A i j)
    (k : ∀ i ∈ s, w () (f i) = v () i) :
    B.span t w = A.span s v := by
  let e : s ≃ t := hf.equiv
  have row : QMat.pick t * w.adj = (QMat.pick s * v.adj).renL e := by
    apply QMat.ext
    rintro i ⟨⟩
    obtain ⟨j, rfl⟩ := e.surjective i
    rw [QMat.renL_apply _ e.injective, QMat.pick_mul_apply, QMat.pick_mul_apply,
      QMat.adj_apply, QMat.adj_apply]
    exact congrArg star (k j j.property)
  erw [span, span, ← ren_restr_of_bijOn hf h, row, inv_ren _ e.bijective,
    quad_ren _ _ e.injective]

variable [DecidableEq κ]

theorem On.span_ren_of_subset (ha : A.On s) (hv : v.Cols s) (hf : Set.InjOn f s)
    {s' : Finset ι} (hs : s' ⊆ s) :
    (A.ren f).span (s'.image f) (v.renR f) = A.span s' v :=
  span_of_bijOn (bijOn_finsetImage (hf.mono hs))
    (fun _ hi _ hj => ha.ren_apply hf (hs hi) (hs hj))
    (fun _ hi => hv.renR_apply hf _ (hs hi))

theorem On.span_ren (ha : A.On s) (hv : v.Cols s) (hf : Set.InjOn f s) :
    (A.ren f).span (s.image f) (v.renR f) = A.span s v :=
  ha.span_ren_of_subset hv hf (Finset.Subset.refl s)

theorem span_ren (A : HMat ι) (s : Finset ι) (v : QRow ι) (hf : Function.Injective f) :
    (A.ren f).span (s.image f) (v.renR f) = A.span s v :=
  span_of_bijOn (bijOn_finsetImage hf.injOn)
    (fun _ _ _ _ => ren_apply _ hf _ _) (fun _ _ => QMat.renR_apply _ hf _ _)

end OAI.NumberTheory.BSD.RADCOM.HMat
