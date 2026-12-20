module
public import OAI.NumberTheory.BSD.RADCOM.C13.MixedDefs
public import OAI.NumberTheory.BSD.RADCOM.Pencil.Core
public import OAI.NumberTheory.BSD.RADCOM.HMat.Mask
public import OAI.NumberTheory.BSD.RADCOM.QMat.Coords
public import OAI.NumberTheory.BSD.RADCOM.Pencil.Positive.Defs
public import OAI.NumberTheory.BSD.RADCOM.HMat.Det
import OAI.NumberTheory.BSD.RADCOM.C13.MixedProduct
import OAI.NumberTheory.BSD.RADCOM.C13.RatConvex
import OAI.NumberTheory.BSD.RADCOM.HMat.DetBlock
import OAI.NumberTheory.BSD.RADCOM.Pencil.Domain

/-!
# Determinant recognition

Suppose `f` nonnegative on a mixed width domain (positive marker block,
unrestricted auxiliary block and cross), concave along positive rank-one
steps. Then `f` depends only on the marker block, is nondecreasing, and
decreases after division by the determinant. In particular a determinant
law can be verified on scalar widths.

We allow a tail: the "determinant" is then of the block minus tail.
No regularity or growth assumptions are needed.
-/

public section

namespace OAI.NumberTheory.BSD.RADCOM
open HMat

/-! ## Determinant along a line -/

namespace HMat

section
variable {ι : Type} {s : Finset ι} {A B : HMat ι}

theorem onSet_eq_restr (A : HMat ι) (s : Finset ι) :
    A.onSet s = (A.restr s).pull (QMat.pick s) := by
  rw [onSet_coe, restr_pull_pick]

theorem restr_onSet_self (A : HMat ι) (s : Finset ι) :
    (A.onSet s).restr s = A.restr s := by
  rw [onSet_eq_restr, pull_pick_restr]

theorem restr_le_restr_iff : A.restr s ≤ B.restr s ↔ A.onSet s ≤ B.onSet s := by
  rw [← (on_onSet_coe ..).restr_le_restr_iff (on_onSet_coe ..),
    restr_onSet_self, restr_onSet_self]

theorem restr_eq_restr_iff : A.restr s = B.restr s ↔ A.onSet s = B.onSet s := by
  rw [le_antisymm_iff, restr_le_restr_iff, restr_le_restr_iff, ← le_antisymm_iff]

theorem restr_eq_zero_iff : A.restr s = 0 ↔ A.onSet s = 0 := by
  rw [← zero_restr, restr_eq_restr_iff, onSet_zero]

end

theorem Step.det_line {d A : HMat ℕ} {m : Finset ℕ}
    (hd : d.Step) (ha : A.PosDefOn m) :
    ∃ k : ℝ, 0 ≤ k ∧ (0 < k ↔ d.onSet m ≠ 0) ∧ ∀ r : ℝ,
      ((A + r • d).PosDefOn m ↔ 0 < 1 + r * k) ∧
      ((A + r • d).restr m).det = (A.restr m).det * |1 + r * k| := by
  obtain ⟨x,c,hc,hx⟩ : ∃ (x : QCol m) (c : ℝ), 0 < c ∧ d.restr m = c • x.cov := by
    obtain ⟨_,u,q,_,hq,rfl⟩ := hd
    refine ⟨QMat.pick m * u.adj, q, by exact_mod_cast hq, ?_⟩
    rw [QMat.cov_mul, QMat.cov_adj, ← restr_eq,
      ← Rat.cast_smul_eq_qsmul ℝ, smul_restr]
  have hk : 0 < (A.restr m)⁻¹.quad x ↔ x ≠ 0 :=
    ⟨fun h eq => by simp [eq] at h, fun h => ha.restr.inv h⟩
  refine ⟨c * (A.restr m)⁻¹.quad x, ?_, ?_, fun r => ?_⟩
  · by_cases h : x = 0
    · simp [h]
    · exact (mul_pos hc (hk.mpr h)).le
  · rw [mul_pos_iff_of_pos_left hc, hk, Ne, Ne, ← restr_eq_zero_iff,
      hx, smul_eq_zero_iff_right hc.ne', QMat.cov_eq_zero]
  · rw [← posDef_restr_iff, add_restr, smul_restr, hx, smul_smul, ← mul_assoc]
    exact ⟨posDef_update_iff ha.restr, det_update ha.restr.isUnit ..⟩

end HMat

/-! ## Concavity -/

/-- Nonnegative square-concave function (on an upper-closed domain). -/
structure SqConcave (s : Finset ℕ) (D : Set (HMat ℕ)) (f : HMat ℕ → ℝ) : Prop where
  nonneg {A} : A ∈ D → 0 ≤ f A
  midpoint {A d : HMat ℕ} : A ∈ D → d.On s → d.Step →
    f A + f (A+d+d) ≤ 2 * f (A+d)

namespace SqConcave

variable {s : Finset ℕ} {D : Set (HMat ℕ)} {f : HMat ℕ → ℝ} {A d : HMat ℕ}

section
variable (h : SqConcave s D f) (hD : Pen.Domain s D)
include h hD

private lemma neg_convex {r : ℚ} (ha : A + r • d ∈ D) (hon : d.On s) (hd : d.Step) :
    MidConvex r (fun x => -f (A + x • d)) := by
  intro x t hx ht
  have hx' : A + x • d ∈ D := by
    rw [show A + x • d = A + r • d + (x-r) • d by rw [sub_smul]; abel]
    exact hD.add_step ha (hon.rat_smul _) (hd.rat_smul (sub_nonneg.mpr hx))
  simpa only [add_smul, ← add_assoc, two_mul, ← neg_add, neg_le_neg_iff] using
    h.midpoint hx' (hon.rat_smul _) (hd.rat_smul ht.le)

lemma step (ha : A ∈ D) (hon : d.On s) (hd : d.Step) :
    f A ≤ f (A+d) := by
  by_contra! hlt
  obtain ⟨q,hq⟩ := exists_rat_gt (max 1 (f A / (f A - f (A+d))))
  have h1q : 1 ≤ q := by exact_mod_cast ((le_max_left ..).trans hq.le)
  have hx := (div_lt_iff₀ (sub_pos.mpr hlt)).mp ((le_max_right ..).trans_lt hq)
  have hy := h.nonneg (hD.add_step ha (hon.rat_smul _) (hd.rat_smul (zero_le_one.trans h1q)))
  have hc := (h.neg_convex hD (r := 0) (A := A) (by simpa using ha) hon hd).chord
    le_rfl zero_le_one h1q
  simp only [Rat.cast_one, Rat.cast_zero, zero_smul, add_zero, one_smul] at hc
  linarith only [hc, hx, hy]

lemma monotoneOn [Pen.Steps] : MonotoneOn f D := fun A ha _ hb hab =>
  hD.walk (P := fun X => f A ≤ f X) ha hb hab le_rfl fun _ hw _ hon hd ih =>
    ih.trans (h.step hD (hD.add_step hw hon hd) hon hd)

lemma step_le (ha : A ∈ D) (hon : d.On s) (hd : d.Step) {k : ℝ} (hk : 0 ≤ k)
    (hline : ∀ r : ℚ, 0 < 1 + r * k → A + r • d ∈ D) :
    f (A+d) ≤ f A * (1+k) := by
  refine le_of_forall_pos_le_add fun ε hε => ?_
  have hp : 0 < f A + 1 := by linarith only [h.nonneg ha]
  obtain ⟨q,hqk,hq⟩ := exists_rat_btwn (lt_add_of_pos_right k (div_pos hε hp))
  have hqp := hk.trans_lt hqk
  have hr : -q⁻¹ ≤ 0 := neg_nonpos.mpr (inv_nonneg.mpr (by exact_mod_cast hqp.le))
  have hm := hline (-q⁻¹) (by
    rw [Rat.cast_neg, Rat.cast_inv, neg_mul, ← sub_eq_add_neg,
      sub_pos, inv_mul_lt_iff₀ hqp, mul_one]
    exact hqk)
  have hc := (h.neg_convex hD hm hon hd).chord le_rfl hr zero_le_one
  simp only [Rat.cast_one, Rat.cast_zero, Rat.cast_neg, Rat.cast_inv,
    zero_smul, add_zero, one_smul] at hc
  have hi : (q : ℝ)⁻¹ * (f (A+d) - f A) ≤ f A := by
    linarith only [hc, h.nonneg hm]
  rw [inv_mul_le_iff₀ hqp] at hi
  have hqe := (lt_div_iff₀ hp).mp (sub_lt_iff_lt_add'.mpr hq)
  linarith only [hi, hqk, hqe]

end

/-! ## Ratio bound -/

variable {m u : Finset ℕ} {t B : HMat ℕ}
variable (h : SqConcave (m ∪ u) (mixedDom m u t) f)
include h

lemma ratio_step (ha : A ∈ mixedDom m u t) (hon : d.On (m ∪ u)) (hd : d.Step) :
    f (A+d) / ((A+d-t).restr m).det ≤ f A / ((A-t).restr m).det := by
  obtain ⟨k,hk,-,hk'⟩ := hd.det_line ha.2
  have hline (r : ℚ) (hr : 0 < 1 + r * k) : A + r • d ∈ mixedDom m u t :=
    ⟨ha.1.add ((hd.width hon).rat_smul _), by
      rw [add_sub_right_comm, ← Rat.cast_smul_eq_qsmul ℝ]
      exact (hk' _).1.mpr hr⟩
  have hb := mixedDom.add_step ha hd hon
  have he := (hk' 1).2
  rw [one_smul, one_mul, abs_of_pos (by positivity)] at he
  rw [div_le_div_iff₀ hb.2.restr.det_pos ha.2.restr.det_pos,
    add_sub_right_comm, he, ← mul_assoc, mul_right_comm (f A)]
  exact mul_le_mul_of_nonneg_right
    (h.step_le (mixedDom.domain ..) ha hon hd hk hline) (det_nonneg _)

variable [Pen.Steps]

lemma antitoneOn_ratio :
    AntitoneOn (fun A => f A / ((A-t).restr m).det) (mixedDom m u t) := by
  let g A := f A / ((A-t).restr m).det
  intro A ha _ hb hab
  exact (mixedDom.domain ..).walk (P := fun X => g X ≤ g A) ha hb hab le_rfl
    fun _ hw _ hon hd ih => (h.ratio_step (mixedDom.add_step hw hd hon) hon hd).trans ih

omit h [Pen.Steps] in
/-- To compare A,B known ordered only on marker blocks, take a
common upper bound with marker block arbitrarily close to B's. -/
theorem _root_.OAI.NumberTheory.BSD.RADCOM.mixedDom.upper_pair
    (ha : A ∈ mixedDom m u t) (hb : B ∈ mixedDom m u t) (hab : A.onSet m ≤ B.onSet m)
    {q : ℚ} (hq : 0 < q) :
    ∃ C ∈ mixedDom m u t, A ≤ C ∧ B ≤ C ∧
      C.onSet m = (B + q • diagId m).onSet m := by
  have hp : (B + q • diagId m - A).PosDefOn m :=
    ((posDefOn_diagId m).rat_smul hq).of_onSet_le (by
      rw [onSet_sub, onSet_add, le_sub_iff_add_le']
      exact add_le_add hab le_rfl)
  have hb' : (B + q • diagId m).Width (m ∪ u) :=
    hb.1.add (((Width.diagId _).rat_smul _).mono Finset.subset_union_left)
  obtain ⟨r,hr,h⟩ := hp.extend_nonneg (t := u \ m) (by
    rw [Finset.union_sdiff_self_eq_union]
    exact hb'.on.sub ha.1.on)
  rw [← add_sub_right_comm, sub_nonneg] at h
  have hr' := (Width.diagId (u \ m)).rat_smul r
  refine ⟨_, mixedDom.upper ha (hb'.add (hr'.mono
    (Finset.sdiff_subset.trans Finset.subset_union_right))) h, h, ?_, ?_⟩
  · rw [add_assoc]
    exact le_add_of_nonneg_right (add_nonneg (smul_nonneg hq.le (diagId_nonneg _))
      (smul_nonneg hr.le (diagId_nonneg _)))
  · rw [onSet_add, hr'.on.onSet_eq_zero Finset.disjoint_sdiff.symm, add_zero]

open Filter Topology in
theorem mono (ha : A ∈ mixedDom m u t) (hb : B ∈ mixedDom m u t)
    (hab : A.onSet m ≤ B.onSet m) :
    f A ≤ f B := by
  have hbdet := hb.2.restr.det_pos
  let g (q : ℚ) := ((B + q • diagId m - t).restr m).det
  have hg : Continuous g := by
    unfold g
    simp_rw [← Rat.cast_smul_eq_qsmul ℝ]
    fun_prop
  have hl : Tendsto g (𝓝[>] 0) (𝓝 ((B-t).restr m).det) := by
    simpa [g] using (hg.tendsto 0).mono_left (nhdsWithin_le_nhds (s := Set.Ioi 0))
  refine (mul_le_mul_iff_left₀ hbdet).mp (ge_of_tendsto (hl.const_mul (f B)) ?_)
  filter_upwards [self_mem_nhdsWithin] with q hq
  obtain ⟨C,hc,hac,hbc,e⟩ := mixedDom.upper_pair ha hb hab hq
  rw [show g q = ((C-t).restr m).det from congrArg HMat.det
    (restr_eq_restr_iff.mpr (by rw [onSet_sub, onSet_sub, e]))]
  rw [← div_le_div_iff₀ hc.2.restr.det_pos hbdet]
  exact le_trans (div_le_div_of_nonneg_right (h.monotoneOn (mixedDom.domain ..) ha hc hac)
    hc.2.restr.det_pos.le) (h.antitoneOn_ratio hb hc hbc)

theorem eq (ha : A ∈ mixedDom m u t) (hb : B ∈ mixedDom m u t)
    (hab : A.onSet m = B.onSet m) :
    f A = f B :=
  le_antisymm (h.mono ha hb hab.le) (h.mono hb ha hab.ge)

theorem onSet (ha : A ∈ mixedDom m u t) : f (A.onSet m) = f A :=
  h.eq (mixedDom.onSet_markers ha u) ha (onSet_idem ..)

theorem ratio (ha : A ∈ mixedDom m u t) (hb : B ∈ mixedDom m u t)
    (hab : A.onSet m ≤ B.onSet m) :
    f B / ((B-t).restr m).det ≤ f A / ((A-t).restr m).det := by
  simpa only [h.onSet ha, h.onSet hb, sub_restr, restr_onSet_self] using
    h.antitoneOn_ratio (mixedDom.onSet_markers ha u) (mixedDom.onSet_markers hb u) hab

/-! ## Recognition -/

theorem det_tail (ht : t.Width (m ∪ u)) {c : ℝ}
    (scalar : ∀ q : ℚ, 0 < q → f (t + q • diagId m) = c * (q : ℝ)^m.card)
    (ha : A ∈ mixedDom m u t) :
    f A = c * ((A-t).restr m).det := by
  have val (q : ℚ) (hq : 0 < q) :
      f (t + q • diagId m) / ((t + q • diagId m - t).restr m).det = c := by
    rw [div_eq_iff (mixedDom.tail_add ht hq).2.restr.det_pos.ne',
      scalar q hq, add_sub_cancel_left, ← Rat.cast_smul_eq_qsmul ℝ,
      smul_restr, restr_diagId, det_smul, abs_of_pos (by exact_mod_cast hq)]
    simp
  rw [← div_eq_iff ha.2.restr.det_pos.ne']
  apply le_antisymm
  · obtain ⟨q,hq,hl⟩ := ha.2.exists_sub_rat_smul (diagId m)
    rw [← val q hq]
    refine h.ratio (mixedDom.tail_add ht hq) ha ?_
    simpa only [onSet_sub, sub_sub, sub_nonneg, onSet_add] using
      hl.onSet_self.nonneg (on_onSet_coe ..)
  · obtain ⟨q,hq,hu⟩ := (posDefOn_diagId m).exists_le_rat_smul
      (on_diagId m) (on_onSet_coe (A-t) m)
    rw [← val q hq]
    refine h.ratio ha (mixedDom.tail_add ht hq) ?_
    rw [onSet_add, ((on_diagId m).rat_smul q).onSet_eq,
      ← sub_le_iff_le_add', ← onSet_sub]
    exact hu

omit h

theorem det (h : SqConcave (m ∪ u) (mixedDom m u 0) f) {c : ℝ}
    (scalar : ∀ q : ℚ, 0 < q → f (q • diagId m) = c * (q : ℝ)^m.card)
    (ha : A ∈ mixedDom m u 0) :
    f A = c * (A.restr m).det := by
  simpa using h.det_tail (c := c) .zero (by simpa using scalar) ha

theorem det_pd (h : SqConcave m (Pen.pdDom m) f) {c : ℝ}
    (scalar : ∀ q : ℚ, 0 < q → f (q • diagId m) = c * (q : ℝ)^m.card)
    (ha : A.PD m) :
    f A = c * (A.restr m).det := by
  have hh : SqConcave (m ∪ ∅) (mixedDom m ∅ 0) f := by
    rwa [Finset.union_empty, mixedDom.empty_right_zero]
  exact hh.det scalar ((mixedDom.empty_right_zero m).symm.subset ha)

end SqConcave

theorem mixedDom.back_small {m u : Finset ℕ} {A d : HMat ℕ} (ha : A ∈ mixedDom m u 0)
    (hon : d.On (m ∪ u)) (hd : d.Step) (hne : d.onSet m ≠ 0)
    (c : ℝ) {ε : ℝ} (hε : 0 < ε) :
    ∃ B ∈ mixedDom m u 0, c * (B.restr m).det < ε ∧ ∃ q : ℚ, B + q • d = A := by
  obtain ⟨hw,hp⟩ := mixedDom.mem_zero.mp ha
  obtain ⟨k,-,hk,hk'⟩ := hd.det_line hp
  have hk := hk.mpr hne
  let M := max 1 (c * (A.restr m).det)
  have hM : 0 < M := lt_max_of_lt_left zero_lt_one
  have h : -1 < ε / M - 1 := by linarith only [div_pos hε hM]
  obtain ⟨r,hr,hr'⟩ := exists_rat_btwn (div_lt_div_of_pos_right h hk)
  rw [div_lt_iff₀ hk, neg_lt_iff_pos_add, add_comm] at hr
  rw [lt_div_iff₀ hk, lt_sub_iff_add_lt', lt_div_iff₀ hM, mul_comm _ M] at hr'
  refine ⟨_, mixedDom.mem_zero.mpr ⟨hw.add ((hd.width hon).rat_smul r), ?_⟩,
    ?_, -r, by simp⟩
  · rw [← Rat.cast_smul_eq_qsmul ℝ]
    exact (hk' _).1.mpr hr
  · rw [← Rat.cast_smul_eq_qsmul ℝ, (hk' _).2, abs_of_pos hr, ← mul_assoc]
    exact lt_of_le_of_lt (mul_le_mul_of_nonneg_right (le_max_right ..) hr.le) hr'

end OAI.NumberTheory.BSD.RADCOM
