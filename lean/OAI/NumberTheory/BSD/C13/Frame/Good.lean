module

public import OAI.NumberTheory.BSD.C13.Frame.Blocks
import OAI.NumberTheory.BSD.AG.Widths.Cross
import OAI.NumberTheory.BSD.AG.FMat.Order
import OAI.NumberTheory.BSD.AG.Widths.Restrict

/-!
# Valid widths, squares and centers on split scopes
-/

@[expose] public section

noncomputable section
open scoped ComplexOrder

namespace OAI.NumberTheory.BSD

variable {I J : Scope} (S : Split J) {V W : Width} {x : MarkRow} {c : Color} {i : Axis}

lemma RealRow.uniform (h : RealRow c x) : Uniform x.support c := by
  constructor
  · intro i hi
    by_contra he
    exact Finsupp.mem_support_iff.mp hi (h.cross he)
  · intro i hi
    rw [← Bool.not_eq_false]
    intro he
    exact Finsupp.mem_support_iff.mp hi (h.divided he)

lemma GoodRowIn.smul_outer (h : GoodRowIn J c x) (q : ℚ) : GoodWidthIn J (q • FMat.outer x) :=
  let g : GoodRowIn x.support c x := ⟨h.1,le_rfl⟩
  (g.outer.qsmul h.1.toRealRow.uniform.2 q).mono h.2

namespace Split

lemma rowBlock_eq_vecMul (I x) : rowBlock I x = (projW I).vecMul x := by
  ext1 i
  rw [rowBlock_apply, projW, FMat.vecMul_proj_apply]

include S in
lemma good_axis (hi : i ∈ J) : GoodRowIn J .E i.row :=
  .axis hi (S.uniform.1 hi) (S.allDiv hi)

lemma good_axis_m (hi : i ∈ S.m) : GoodRowIn S.m .E i.row :=
  .axis hi (S.uniform_m.1 hi) (S.allDiv_m hi)

lemma good_axis_u (hi : i ∈ S.u) : GoodRowIn S.u .E i.row :=
  .axis hi (S.uniform_u.1 hi) (S.allDiv_u hi)

lemma scale_outer (h : x.support ⊆ J) (t) :
    S.scale t (FMat.outer x) = FMat.outer (S.mRow x + t • S.uRow x) := by
  rw [scale_def, mm_outer, uu_outer, S.mu_outer h, outer_add,
    crossW_smul_right, FMat.outer_smul_of_trivial]
  exact add_right_comm _ _ _

end Split

namespace GoodWidthIn

lemma mm (h : GoodWidthIn J W) : GoodWidthIn S.m (S.mm W) :=
  h.restrict _

lemma uu (h : GoodWidthIn J W) : GoodWidthIn S.u (S.uu W) :=
  h.restrict _

lemma mm' (h : GoodWidthIn J W) : GoodWidthIn J (S.mm W) :=
  (h.mm S).mono S.m_sub

lemma uu' (h : GoodWidthIn J W) : GoodWidthIn J (S.uu W) :=
  (h.uu S).mono S.u_sub

lemma mu (h : GoodWidthIn J W) : GoodWidthIn J (S.mu W) :=
  (h.sub (h.mm' S)).sub (h.uu' S)

lemma scale (h : GoodWidthIn J W) (t) : GoodWidthIn J (S.scale t W) :=
  ((h.mm' S).add ((h.mu S).qsmul S.allDiv _)).add
    ((h.uu' S).qsmul S.allDiv _)

end GoodWidthIn

namespace GoodRowIn

lemma rowBlock (h : GoodRowIn J c x) (I) : GoodRowIn I c (Split.rowBlock I x) := by
  rw [Split.rowBlock_eq_vecMul]
  exact h.vecMul .proj FMat.In.proj.2

lemma mRow (h : GoodRowIn J c x) : GoodRowIn S.m c (S.mRow x) :=
  h.rowBlock _

lemma uRow (h : GoodRowIn J c x) : GoodRowIn S.u c (S.uRow x) :=
  h.rowBlock _

end GoodRowIn

namespace RealWidthIn

lemma mm (h : RealWidthIn J W) : RealWidthIn S.m (S.mm W) :=
  h.restrict _

lemma uu (h : RealWidthIn J W) : RealWidthIn S.u (S.uu W) :=
  h.restrict _

lemma mm' (h : RealWidthIn J W) : RealWidthIn J (S.mm W) :=
  (h.mm S).mono S.m_sub

lemma uu' (h : RealWidthIn J W) : RealWidthIn J (S.uu W) :=
  (h.uu S).mono S.u_sub

lemma mu (h : RealWidthIn J W) : RealWidthIn J (S.mu W) :=
  (h.sub (h.mm' S)).sub (h.uu' S)

lemma scale (h : RealWidthIn J W) (t) : RealWidthIn J (S.scale t W) :=
  ((h.mm' S).add ((h.mu S).qsmul _)).add
    ((h.uu' S).qsmul _)

end RealWidthIn

namespace RealRowIn

lemma rowBlock (h : RealRowIn J c x) (I) : RealRowIn I c (Split.rowBlock I x) := by
  rw [Split.rowBlock_eq_vecMul]
  exact h.vecMul .proj FMat.In.proj.2

lemma mRow (h : RealRowIn J c x) : RealRowIn S.m c (S.mRow x) :=
  h.rowBlock _

lemma uRow (h : RealRowIn J c x) : RealRowIn S.u c (S.uRow x) :=
  h.rowBlock _

end RealRowIn

namespace EStep

lemma good (h : EStep J W) : GoodWidthIn J W := by
  obtain ⟨x,q,hx,_,rfl⟩ := h
  exact hx.smul_outer q

lemma nonneg (h : EStep J W) : 0 ≤ W := by
  obtain ⟨x,q,_,hq,rfl⟩ := h
  rw [← Rat.cast_smul_eq_qsmul ℝ]
  exact smul_nonneg (Rat.cast_nonneg.mpr hq.le) (FMat.outer_nonneg x)

lemma mono (h : EStep I W) (sub : I ⊆ J) : EStep J W := by
  obtain ⟨x,q,hx,hq,rfl⟩ := h
  exact ⟨x,q,hx.mono sub,hq,rfl⟩

lemma outer (h : GoodRowIn J .E x) : EStep J (FMat.outer x) :=
  ⟨x,1,h,one_pos,(one_smul _ _).symm⟩

lemma zero : EStep J 0 := by
  simpa using (outer (J := J) .zero)

lemma smul (h : EStep J W) {r : ℚ} (hr : 0 ≤ r) : EStep J (r • W) := by
  obtain rfl | hr := hr.eq_or_lt
  · rw [zero_smul]
    exact zero
  obtain ⟨x,q,hx,hq,rfl⟩ := h
  exact ⟨x,r*q,hx,mul_pos hr hq,smul_smul ..⟩

lemma smul_outer (h : GoodRowIn J .E x) {q : ℚ} (hq : 0 ≤ q) :
    EStep J (q • FMat.outer x) :=
  (outer h).smul hq

lemma block (h : EStep J W) (I) : EStep I (Split.block I W) := by
  obtain ⟨x,q,hx,hq,rfl⟩ := h
  rw [map_smul, Split.block_outer]
  exact smul_outer (hx.rowBlock I) hq.le

lemma mm (h : EStep J W) : EStep S.m (S.mm W) := h.block S.m
lemma uu (h : EStep J W) : EStep S.u (S.uu W) := h.block S.u

lemma scale (h : EStep J W) (t) : EStep J (S.scale t W) := by
  obtain ⟨x,q,hx,hq,rfl⟩ := h
  rw [map_smul, S.scale_outer hx.2]
  refine smul_outer ?_ hq.le
  exact ((hx.mRow S).mono S.m_sub).add (((hx.uRow S).mono S.u_sub).qsmul t)

lemma pullW (h : EStep I W) {A : Width} (ha : GoodSubst A) (hs : A.Cols J) :
    EStep J (pullW A W) := by
  obtain ⟨x,q,hx,hq,rfl⟩ := h
  rw [pullW_smul, pullW_outer]
  exact smul_outer (hx.vecMul ha hs) hq.le

end EStep

namespace Split

variable {a b : Axis → ℚ} {p p' : Axis → MarkRow}

lemma good_diag_m (a) : GoodWidthIn S.m (S.diag a) :=
  .sum fun _ hi => (S.good_axis_m hi).smul_outer _

lemma good_diag (a) : GoodWidthIn J (S.diag a) :=
  (S.good_diag_m a).mono S.m_sub

lemma diag_nonneg (ha : ∀ i ∈ S.m, 0 ≤ a i) : 0 ≤ S.diag a :=
  Finset.sum_nonneg fun i hi =>
    (EStep.smul_outer (S.good_axis_m hi) (ha i hi)).nonneg

lemma diag_mono (h : ∀ i ∈ S.m, a i ≤ b i) : S.diag a ≤ S.diag b := by
  rw [← sub_nonneg, ← diag_sub]
  exact S.diag_nonneg fun i hi => sub_nonneg.mpr (h i hi)

lemma centers_zero : S.Centers 0 := fun _ _ => .zero

variable {S}

namespace Centers

lemma add (hp : S.Centers p) (h : S.Centers p') : S.Centers (p+p') :=
  fun i hi => (hp i hi).add (h i hi)

lemma smul (hp : S.Centers p) (t : ℚ) : S.Centers (t • p) :=
  fun i hi => (hp i hi).qsmul t

lemma update (hp : S.Centers p) (i) (h : GoodRowIn S.u .E x) :
    S.Centers (Function.update p i x) := by
  intro j hj
  rcases eq_or_ne j i with rfl|hne
  · simpa using h
  · simpa [hne] using hp j hj

lemma row (hp : S.Centers p) (hi : i ∈ S.m) :
    GoodRowIn J .E (i.row - p i) :=
  (S.good_axis (S.m_sub hi)).sub ((hp i hi).mono S.u_sub)

lemma mRow (hp : S.Centers p) (hi : i ∈ S.m) : S.mRow (i.row - p i) = i.row := by
  rw [map_sub, S.mRow_of_m (S.good_axis_m hi).2, S.mRow_of_u (hp i hi).2, sub_zero]

lemma uRow (hp : S.Centers p) (hi : i ∈ S.m) : S.uRow (i.row - p i) = -(p i) := by
  rw [map_sub, S.uRow_of_m (S.good_axis_m hi).2, S.uRow_of_u (hp i hi).2, zero_sub]

lemma good (hp : S.Centers p) (a) : GoodWidthIn J (S.center a p) :=
  .sum fun _ hi => (hp.row hi).smul_outer _

lemma nonneg (hp : S.Centers p) (ha : ∀ i ∈ S.m, 0 ≤ a i) : 0 ≤ S.center a p :=
  Finset.sum_nonneg fun i hi => (EStep.smul_outer (hp.row hi) (ha i hi)).nonneg

lemma mono (hp : S.Centers p) (h : ∀ i ∈ S.m, a i ≤ b i) : S.center a p ≤ S.center b p := by
  rw [← sub_nonneg, ← center_sub]
  exact hp.nonneg fun i hi => sub_nonneg.mpr (h i hi)

lemma mm (hp : S.Centers p) (a) :
    S.mm (S.center a p) = S.diag a := by
  rw [center, diag, map_sum]
  refine Finset.sum_congr rfl fun i hi => ?_
  rw [map_smul, mm_outer, hp.mRow hi]

lemma uu (hp : S.Centers p) (a) :
    S.uu (S.center a p) = ∑ i ∈ S.m, a i • FMat.outer (p i) := by
  rw [center, map_sum]
  refine Finset.sum_congr rfl fun i hi => ?_
  rw [map_smul, uu_outer, hp.uRow hi, FMat.outer_neg]

lemma mu (hp : S.Centers p) (a) :
    S.mu (S.center a p) = -∑ i ∈ S.m, a i • crossW i.row (p i) := by
  rw [center, map_sum, ← Finset.sum_neg_distrib]
  refine Finset.sum_congr rfl fun i hi => ?_
  rw [map_smul, S.mu_outer (hp.row hi).2, hp.mRow hi, hp.uRow hi,
    crossW_neg_right, smul_neg]

lemma scale (hp : S.Centers p) (t a) :
    S.scale t (S.center a p) = S.center a (t • p) := by
  rw [center, center, map_sum]
  refine Finset.sum_congr rfl fun i hi => ?_
  rw [map_smul, S.scale_outer (hp.row hi).2, hp.mRow hi, hp.uRow hi, smul_neg]
  rfl

end Centers

lemma Positive.diag_nonneg (ha : S.Positive a) : 0 ≤ S.diag a :=
  S.diag_nonneg fun i hi => (ha i hi).le

lemma Positive.center_nonneg (ha : S.Positive a) (hp : S.Centers p) : 0 ≤ S.center a p :=
  hp.nonneg fun i hi => (ha i hi).le

end Split

namespace C13.Pairs

variable {ι : Type*} {S : Split J} (P : Pairs S ι)

lemma lam_good : GoodRowIn J .E P.lam.row :=
  S.good_axis (S.u_sub P.lam_mem)

lemma mu_good (i) : GoodRowIn J .E (P.mu i).row :=
  S.good_axis (S.u_sub (P.mu_mem i))

lemma y_good (i) : GoodRowIn J .E (P.y i).row :=
  S.good_axis (S.m_sub (P.y_mem i))

lemma z_good (i) : GoodRowIn J .E (P.z i).row :=
  S.good_axis (S.m_sub (P.z_mem i))

lemma centers_shift (t) : S.Centers (P.shift t) := by
  intro j hj
  rcases P.cover j hj with ⟨i,rfl⟩|⟨i,rfl⟩
  · rw [shift_y]
    exact (S.good_axis_u P.lam_mem).qsmul _
  · rw [shift_z]
    exact (S.good_axis_u (P.mu_mem i)).qsmul _

lemma good_center (a c t) : GoodWidthIn J (P.center a c t) :=
  (P.centers_shift t).good _

@[simp] lemma mm_center (a c t) :
    S.mm (P.center a c t) = S.diag (P.coef a c) :=
  (P.centers_shift t).mm _

lemma scale_center (q a c t) :
    S.scale q (P.center a c t) = P.center a c (q • t) := by
  rw [center, (P.centers_shift t).scale, center, shift_smul]

lemma tile_expand (i b w q) :
    P.tile i b w q = P.tile i b w 0
      + (-q) • (b • crossW (P.y i).row P.lam.row + w • crossW (P.z i).row (P.mu i).row)
      + q^2 • (b • FMat.outer P.lam.row + w • FMat.outer (P.mu i).row) := by
  rw [tile_zero, tile, outer_sub, outer_sub]
  simp only [FMat.outer_smul_of_trivial, crossW_smul_right,
    smul_add, smul_sub, neg_mul, neg_smul, smul_smul]
  rw [mul_comm q b, mul_comm q w, mul_comm (q^2) b, mul_comm (q^2) w]
  abel

lemma center_update_sub [DecidableEq ι] (a c) {t i} (h : t i = 0) (q) :
    P.center a c (Function.update t i q) = P.center a c t
      + (-q) • (a i • crossW (P.y i).row P.lam.row + c i • crossW (P.z i).row (P.mu i).row)
      + q^2 • (a i • FMat.outer P.lam.row + c i • FMat.outer (P.mu i).row) := by
  let := P.fintype
  rw [center_update, h, P.tile_expand _ _ _ q]
  abel

end C13.Pairs

namespace Split

variable {K : Scope} {T T' : Width} {a b : Axis → ℚ} {p : Axis → MarkRow}

lemma block_mono (I) : Monotone (block I) :=
  fun _ _ h => FMat.restrict_le_restrict h I

lemma mm_mono : Monotone S.mm := block_mono S.m
lemma uu_mono : Monotone S.uu := block_mono S.u

lemma mm_nonneg (h : 0 ≤ W) : 0 ≤ S.mm W := by simpa using S.mm_mono h
lemma uu_nonneg (h : 0 ≤ W) : 0 ≤ S.uu W := by simpa using S.uu_mono h

lemma pos_iff : S.pos W ↔ GoodWidthIn J W ∧ (S.mm W).PD S.m := by
  unfold pos
  constructor
  · intro h
    exact ⟨h.good,by simpa using h.pd⟩
  · rintro ⟨h,h'⟩
    exact ⟨h,by simpa using h'⟩

lemma pos_of_pd (hw : GoodWidth W) (h : W.PD J) : S.pos W :=
  S.pos_iff.mpr ⟨⟨hw,h.supp⟩,h.restrict S.m_sub⟩

lemma pos_of_pd_m (hw : GoodWidth W) (h : W.PD S.m) : S.pos W :=
  S.pos_iff.mpr ⟨(GoodWidthIn.mono ⟨hw,h.supp⟩ S.m_sub),by rwa [S.mm_of_m h.supp]⟩

lemma pos_proj : S.pos (projW J) := S.pos_of_pd (.proj S.allDiv) .proj

lemma pos_proj_m : S.pos (projW S.m) := S.pos_of_pd_m (.proj S.allDiv_m) .proj

variable {S}

namespace inTail

lemma pd' (h : S.pos W) : (S.mm W).PD S.m := (S.pos_iff.mp h).2

lemma mono_mm (h : S.inTail T W) (hv : GoodWidthIn J V) (hle : S.mm W ≤ S.mm V) :
    S.inTail T V :=
  ⟨hv,h.pd.mono ((S.mm_supp _).sub (S.mm_supp _)) (sub_le_sub_right hle _)⟩

lemma mono (h : S.inTail T W) (hv : GoodWidthIn J V) (hle : W ≤ V) : S.inTail T V :=
  h.mono_mm hv (S.mm_mono hle)

lemma lower_mm (h : S.inTail T W) (hle : S.mm T' ≤ S.mm T) : S.inTail T' W :=
  ⟨h.good,h.pd.mono ((S.mm_supp _).sub (S.mm_supp _)) (sub_le_sub_left hle _)⟩

lemma lower (h : S.inTail T W) (hle : T' ≤ T) : S.inTail T' W :=
  h.lower_mm (S.mm_mono hle)

lemma le_mm (h : S.inTail T W) : S.mm T ≤ S.mm W :=
  sub_nonneg.mp h.pd.nonneg

lemma pos_of_nn (h : S.inTail T W) (ht : 0 ≤ T) : S.pos W := h.lower ht
lemma to_pos (h : S.inTail T W) (ht : 0 ≤ S.mm T) : S.pos W :=
  h.lower_mm (by simpa using ht)

lemma trans (h₁ : S.inTail T W) (h₂ : S.inTail W V) : S.inTail T V :=
  h₂.lower_mm h₁.le_mm

lemma mm (h : S.inTail T W) : S.inTail T (S.mm W) :=
  h.mono_mm (h.good.mm' S) (S.mm_mm W).ge

lemma mm_left (h : S.inTail T W) : S.inTail (S.mm T) W :=
  h.lower_mm (S.mm_mm T).le

lemma add_both (h : S.inTail T W) (g : S.inTail T' V) : S.inTail (T+T') (W+V) :=
  ⟨h.good.add g.good,by
    rw [map_add,map_add,add_sub_add_comm]
    exact h.pd.add g.pd⟩

lemma add_mm (h : S.inTail T W) (hv : GoodWidthIn J V) (nn : 0 ≤ S.mm V) :
    S.inTail T (W+V) :=
  h.mono_mm (h.good.add hv) (by rw [map_add]; exact le_add_of_nonneg_right nn)

lemma add_pos (h : S.inTail T W) (hv : S.pos V) : S.inTail T (W+V) :=
  h.add_mm hv.good hv.pd'.nonneg

lemma add (h : S.inTail T W) (hv : GoodWidthIn J V) (nn : 0 ≤ V) : S.inTail T (W+V) :=
  h.add_mm hv (S.mm_nonneg nn)

lemma add_step (h : S.inTail T W) (hv : EStep J V) : S.inTail T (W+V) :=
  h.add hv.good hv.nonneg

lemma add_mu (h : S.inTail T W) (hv : GoodWidthIn J V) : S.inTail T (W + S.mu V) :=
  h.add_mm (hv.mu S) (S.mm_mu V).ge

lemma add_u (h : S.inTail T W) (hv : GoodWidthIn S.u V) : S.inTail T (W+V) :=
  h.add_mm (hv.mono S.u_sub) (S.mm_of_u hv.2).ge

lemma sub_u (h : S.inTail T W) (hv : GoodWidthIn S.u V) : S.inTail T (W-V) :=
  sub_eq_add_neg W V ▸ h.add_u hv.neg

lemma scale (h : S.inTail T W) (t) : S.inTail T (S.scale t W) :=
  h.mono_mm (h.good.scale S t) (S.mm_scale t W).ge

lemma center (h : S.inTail T (S.diag a)) (hp : S.Centers p) :
    S.inTail T (S.center a p) :=
  h.mono_mm (hp.good _) (by rw [mm_diag, hp.mm])

lemma smul_both (h : S.inTail T W) {t : ℚ} (ht : 0 < t) :
    S.inTail (t • T) (t • W) :=
  ⟨h.good.qsmul S.allDiv t, by
    rw [map_smul, map_smul, ← smul_sub, ← Rat.cast_smul_eq_qsmul ℝ]
    exact h.pd.smul (Rat.cast_pos.mpr ht)⟩

lemma smul (h : S.pos W) {t : ℚ} (ht : 0 < t) : S.pos (t • W) := by
  simpa using h.smul_both ht

lemma pos_sub (h : S.inTail T W) (ht : GoodWidthIn J T) : S.pos (W-T) :=
  S.pos_iff.mpr ⟨h.good.sub ht, by rw [map_sub]; exact h.pd⟩

end inTail

lemma inTail_iff (ht : GoodWidthIn J T) : S.inTail T W ↔ S.pos (W-T) := by
  refine ⟨fun h => h.pos_sub ht, fun h => ⟨?_,?_⟩⟩
  · simpa using h.good.add ht
  · simpa only [map_sub] using h.pd'

lemma Positive.pd (h : S.Positive a) : (S.diag a).PD S.m := by
  rw [diag_eq]
  exact .diag fun i hi => by simpa [Complex.lt_def] using h i hi

lemma Positive.pos_diag (h : S.Positive a) : S.pos (S.diag a) :=
  S.pos_of_pd_m (S.good_diag a).1 h.pd

lemma Positive.pos_center (h : S.Positive a) (hp : S.Centers p) : S.pos (S.center a p) :=
  h.pos_diag.center hp

variable (S)

lemma pos_diag_iff : S.pos (S.diag a) ↔ S.Positive a := by
  refine ⟨fun h i hi => ?_, Positive.pos_diag⟩
  have := h.pd'.diag_pos hi
  simpa [diag_apply, hi, Complex.lt_def] using this

lemma inTail_diag_iff :
    S.inTail (S.diag a) (S.diag b) ↔ ∀ i ∈ S.m, a i < b i := by
  rw [inTail_iff (S.good_diag a), ← diag_sub, pos_diag_iff]
  simp [Positive]

lemma inTail_diag (h : ∀ i ∈ S.m, a i < b i) : S.inTail (S.diag a) (S.diag b) :=
  S.inTail_diag_iff.mpr h

lemma inTail_center (h : ∀ i ∈ S.m, a i < b i) (hp : S.Centers p) :
    S.inTail (S.diag a) (S.center b p) :=
  (S.inTail_diag h).center hp

lemma inTail_of_empty (h : S.m = ∅) (hw : GoodWidthIn J W) : S.inTail T W := by
  refine ⟨hw,?_⟩
  rw [mm_def, mm_def, h]
  have hempty (A : Width) : A.restrict ∅ ∅ = 0 := by
    ext1 i j; simp [FMat.restrict_apply]
  rw [hempty, hempty, sub_self]
  exact .empty

variable {S} {R : Split I} {R' : Split K}

namespace Sub

lemma inTail (h : R.Sub S) (g : S.inTail T W) : R.inTail T (block I W) := by
  refine ⟨g.good.restrict _,?_⟩
  rw [R.mm_block, ← h.block_mm, ← h.block_mm, ← map_sub]
  have hp := g.pd.restrict h.m
  -- block I vs R.m = I∩S.m
  let D := S.mm W - S.mm T
  have hd : D.In S.m := (S.mm_supp _).sub (S.mm_supp _)
  change (block I D).PD R.m
  have e : block R.m D = block I D := by
    rw [h.m_eq, ← block_block, block_eq hd]
  rwa [← e]

lemma inTail' (h : R.Sub S) (g : S.inTail T W) : R.inTail (block I T) (block I W) :=
  (h.inTail g).lower_mm (R.mm_block T).le

lemma pos (h : R.Sub S) (g : S.pos W) : R.pos (block I W) :=
  h.inTail g

end Sub

namespace Parts₂

lemma inTail (h : Parts₂ R R' S) (g : R.inTail T W) (g' : R'.inTail T' V)
    (ht : T.In I) (ht' : T'.In K) :
    S.inTail (T+T') (W+V) := by
  refine ⟨(g.good.mono h.left_sub.subset).add (g'.good.mono h.right_sub.subset),?_⟩
  rw [map_add, map_add, add_sub_add_comm, h.left_sub.mm g.good.2, h.left_sub.mm ht,
    h.right_sub.mm g'.good.2, h.right_sub.mm ht', ← h.m.union]
  exact g.pd.add_union g'.pd

lemma inTail_left (h : Parts₂ R R' S) (g : R.inTail T W) (g' : R'.pos V)
    (ht : T.In I) : S.inTail T (W+V) := by
  simpa using h.inTail g g' ht .zero

lemma inTail_diag (h : Parts₂ R R' S) (g : R.inTail (R.diag a) W)
    (g' : R'.inTail (R'.diag a) V) :
    S.inTail (S.diag a) (W+V) := by
  rw [h.diag]
  exact h.inTail g g' (R.good_diag _).2 (R'.good_diag _).2

lemma pos (h : Parts₂ R R' S) (g : R.pos W) (g' : R'.pos V) : S.pos (W+V) :=
  h.inTail_left g g' .zero

lemma centers (h : Parts₂ R R' S) (g : R.Centers p) (g' : R'.Centers p) : S.Centers p := by
  intro i hi
  rw [← h.m.union, Finset.mem_union] at hi
  exact hi.elim (fun l => (g i l).mono h.left_sub.u) (fun r => (g' i r).mono h.right_sub.u)

end Parts₂

lemma Extends.inTail (h : R.Extends S K) (g : R.inTail T W)
    (hv : GoodWidth V) (pd : V.PD K) (ht : T.In I) : S.inTail T (W+V) :=
  h.parts.inTail_left g (pos_of_pd _ hv pd) ht

lemma Extends.pos (h : R.Extends S K) (g : R.pos W)
    (hv : GoodWidth V) (pd : V.PD K) : S.pos (W+V) :=
  h.inTail g hv pd .zero

end Split

namespace Split

def scaling (t : ℚ) : Width :=
  FMat.diag J (fun i => if i ∈ S.m then 1 else (t : ℂ))

lemma scaling_supp (t) : (S.scaling t).In J :=
  .diag

lemma scale_eq_pullW (h : W.In J) (t) :
    S.scale t W = pullW (S.scaling t) W := by
  refine (S.scale_supp t h).ext (S.scaling_supp t).2.pullW ?_
  intro i hi j hj
  rw [scale_def, mu_def, scaling, pullW_diag_apply]
  by_cases him : i ∈ S.m <;> by_cases hjm : j ∈ S.m <;>
    simp [mm_apply, uu_apply, mem_u, hi, hj, him, hjm, Rat.smul_def, sq] <;>
    ac_rfl

lemma scale_nonneg (hw : W.In J) (nn : 0 ≤ W) (t) : 0 ≤ S.scale t W := by
  rw [S.scale_eq_pullW hw]
  exact FMat.conj_nonneg nn _

lemma scale_le (hw : W.In J) (hv : V.In J) (hle : W ≤ V) (t) :
    S.scale t W ≤ S.scale t V := by
  rw [← sub_nonneg, ← map_sub]
  exact S.scale_nonneg (hv.sub hw) (sub_nonneg.mpr hle) _

lemma scaling_mul (t q) : S.scaling t * S.scaling q = S.scaling (t*q) := by
  ext1 i j
  rw [scaling, scaling, scaling, FMat.diag_mul_apply, FMat.diag_apply, FMat.diag_apply]
  by_cases h : i ∈ J <;> by_cases g : i ∈ S.m <;> simp [h,g]

lemma scaling_one : S.scaling 1 = projW J := by simp [scaling,projW,FMat.proj]

lemma scale_pd (h : W.PD J) {t : ℚ} (ht : t ≠ 0) : (S.scale t W).PD J := by
  rw [S.scale_eq_pullW h.supp]
  refine h.conj_of_left_inverse (L := S.scaling t⁻¹) (S.scaling_supp t) ?_
  rw [scaling_mul, inv_mul_cancel₀ ht, scaling_one]

lemma scaling_good (t) : GoodSubst (S.scaling t) := by
  unfold scaling
  apply GoodSubst.diag
  · intros; split <;> simp
  · intros; split <;> simp
  · intro i hi; simp [S.allDiv hi]

end Split

namespace C13.Pairs

variable {ι : Type*} {S : Split J} (P : Pairs S ι)

lemma pos_center {a c} (h : S.Positive (P.coef a c)) (t) : S.pos (P.center a c t) :=
  h.pos_center (P.centers_shift t)

lemma inTail_center {T a c} (h : S.inTail T (S.diag (P.coef a c))) (t) :
    S.inTail T (P.center a c t) :=
  h.center (P.centers_shift t)

lemma inTail_center_coef {a c a₀ c₀ : ι → ℚ}
    (ha : ∀ i, a₀ i < a i) (hc : ∀ i, c₀ i < c i) (t) :
    S.inTail (S.diag (P.coef a₀ c₀)) (P.center a c t) := by
  refine P.inTail_center (S.inTail_diag ?_) _
  intro j hj
  rcases P.cover j hj with ⟨i,rfl⟩|⟨i,rfl⟩
  · simpa using ha i
  · simpa using hc i

end C13.Pairs

end OAI.NumberTheory.BSD
