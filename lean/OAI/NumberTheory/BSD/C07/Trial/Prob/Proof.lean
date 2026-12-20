module

public import OAI.NumberTheory.BSD.C07.Trial.Probability
import OAI.NumberTheory.BSD.C07.Trial.Prob.Meter
import OAI.NumberTheory.BSD.C07.Trial.Prob.Moments
import OAI.NumberTheory.BSD.C07.Trial.Prob.Sync
import Mathlib.MeasureTheory.Function.ConditionalExpectation.PullOut

noncomputable section
set_option autoImplicit false

namespace OAI.NumberTheory.BSD.C07.Trial.ProbabilityProof

open MeasureTheory Set Filter
open scoped RealInnerProductSpace Topology

section

variable {α : Type*} {m M : MeasurableSpace α} {μ : Measure α} [IsFiniteMeasure μ]

lemma cond_nonneg {f : α → ℝ} (hm : m ≤ M) (hf : Integrable f μ)
    (h : ∀ s, MeasurableSet[m] s → 0 ≤ ∫ x in s, f x ∂μ) :
    ∀ᵐ x ∂μ, 0 ≤ μ[f | m] x := by
  let s := μ[f | m] ⁻¹' Iic 0
  have hs : MeasurableSet[m] s := stronglyMeasurable_condExp.measurable measurableSet_Iic
  have hn : μ[f | m] ≤ᵐ[μ.restrict s] 0 := ae_restrict_mem (hm _ hs)
  have hh : ∫ x in s, μ[f | m] x ∂μ = 0 :=
    le_antisymm (integral_nonpos_of_ae hn) (setIntegral_condExp hm hf hs ▸ h s hs)
  have hnn : 0 ≤ᵐ[μ.restrict s] fun x ↦ -μ[f | m] x := hn.mono fun _ hx ↦ neg_nonneg.mpr hx
  replace hh := (integral_eq_zero_iff_of_nonneg_ae hnn integrable_condExp.restrict.neg).mp
    (by rw [integral_neg, hh, neg_zero])
  filter_upwards [(ae_restrict_iff' (hm _ hs)).mp hh] with x hx
  exact le_of_not_gt fun he ↦ he.ne (neg_eq_zero.mp (hx he.le))

lemma cond_pos {f : α → ℝ} (hm : m ≤ M) (hf : Integrable f μ) (h : ∀ᵐ x ∂μ, 0 < f x) :
    ∀ᵐ x ∂μ, 0 < μ[f | m] x := by
  let s := μ[f | m] ⁻¹' Iic 0
  have hs : MeasurableSet[m] s := stronglyMeasurable_condExp.measurable measurableSet_Iic
  have hn : μ[f | m] ≤ᵐ[μ.restrict s] 0 := ae_restrict_mem (hm _ hs)
  have hp : 0 ≤ᵐ[μ.restrict s] f := ae_restrict_of_ae (h.mono fun _ hx ↦ hx.le)
  have hh : f =ᵐ[μ.restrict s] 0 := by
    refine (integral_eq_zero_iff_of_nonneg_ae hp hf.restrict).mp
      (le_antisymm ?_ (integral_nonneg_of_ae hp))
    rw [← setIntegral_condExp hm hf hs]
    exact integral_nonpos_of_ae hn
  filter_upwards [(ae_restrict_iff' (hm _ hs)).mp hh, h] with x hx hx'
  exact lt_of_not_ge fun he ↦ hx'.ne' (hx he)

variable {E : Type*} [NormedAddCommGroup E] [InnerProductSpace ℝ E]

def loss (n w : ℝ) (v x : E) := (n + ‖x‖ ^ 2) * w - 2 * ⟪x, v⟫

structure Tight (m : MeasurableSpace α) {M : MeasurableSpace α} (μ : @Measure α M)
    (ν w : α → ℝ) (v X : α → E) : Prop where
  sub : m ≤ M
  rn : BRV μ ν
  rw' : BRV μ w
  rv : BRV μ v
  rx : BRV μ X
  mn : StronglyMeasurable[m] ν
  mx : StronglyMeasurable[m] X
  positive {s} (hs : MeasurableSet[m] s) (y : E) :
    2 * ⟪y, ∫ x in s, v x ∂μ⟫ ≤ (∫ x in s, ν x * w x ∂μ) + ‖y‖ ^ 2 * ∫ x in s, w x ∂μ
  saturate : ∫ x, loss (ν x) (w x) (v x) (X x) ∂μ = 0

namespace Tight

variable {ν w : α → ℝ} {v X : α → E} (T : Tight m μ ν w v X) {y : α → E}

include T

lemma int_loss (ry : BRV μ y) :
    Integrable (fun x ↦ loss (ν x) (w x) (v x) (y x)) μ :=
  (((T.rn.add ry.norm_sq).mul T.rw').sub ((BRV.const 2).mul (ry.inner T.rv))).int

variable [CompleteSpace E]

lemma formula (ry : BRV μ y) (hy : StronglyMeasurable[m] y) :
    μ[fun x ↦ loss (ν x) (w x) (v x) (y x) | m] =ᵐ[μ]
      fun x ↦ loss (ν x) (μ[w | m] x) (μ[v | m] x) (y x) := by
  have i₁ := ((T.rn.add ry.norm_sq).mul T.rw').int
  have i₂ := (ry.inner T.rv).int
  refine (condExp_sub i₁ (i₂.const_mul 2) m).trans ?_
  have h₁ := condExp_mul_of_stronglyMeasurable_left (T.mn.add (hy.norm.pow 2)) i₁ T.rw'.int
  have h₂ := condExp_bilin_of_stronglyMeasurable_left
    (innerSL ℝ : E →L[ℝ] E →L[ℝ] ℝ) hy i₂ T.rv.int
  exact h₁.sub ((condExp_smul (2 : ℝ) _ m).trans (h₂.const_smul 2))

lemma ae_loss (c : E) :
    ∀ᵐ x ∂μ, 0 ≤ loss (ν x) (μ[w | m] x) (μ[v | m] x) c := by
  have h : ∀ s, MeasurableSet[m] s → 0 ≤ ∫ x in s, loss (ν x) (w x) (v x) c ∂μ := by
    intro s hs
    have i₁ := (T.rn.mul T.rw').int.integrableOn (s := s)
    have i₂ := T.rw'.int.restrict (s := s) |>.const_mul (‖c‖ ^ 2)
    have i₃ := T.rv.int.restrict (s := s)
    unfold loss
    simp_rw [add_mul]
    have i₁₂ : Integrable (fun x ↦ ν x * w x + ‖c‖ ^ 2 * w x) (μ.restrict s) :=
      Integrable.add i₁ i₂
    rw [integral_sub i₁₂ ((i₃.const_inner c).const_mul 2),
      integral_add i₁ i₂, integral_const_mul, integral_const_mul, integral_inner i₃]
    exact sub_nonneg.mpr (T.positive hs c)
  filter_upwards [cond_nonneg T.sub (T.int_loss (.const c)) h,
    T.formula (.const c) stronglyMeasurable_const] with x hx hxe using hxe ▸ hx

variable [TopologicalSpace.SeparableSpace E]

open TopologicalSpace in
lemma ae_all_loss :
    ∀ᵐ x ∂μ, ∀ c, 0 ≤ loss (ν x) (μ[w | m] x) (μ[v | m] x) c := by
  filter_upwards [ae_all_iff.mpr fun n ↦ T.ae_loss (denseSeq E n)] with x hx c
  refine (denseRange_denseSeq E).induction_on c ?_ hx
  exact isClosed_le continuous_const (by unfold loss; fun_prop)

lemma ae_min_loss :
    ∀ᵐ x ∂μ, loss (ν x) (μ[w | m] x) (μ[v | m] x) (X x) = 0 := by
  have h := T.formula T.rx T.mx
  have h' : 0 ≤ᵐ[μ] μ[fun x ↦ loss (ν x) (w x) (v x) (X x) | m] := by
    filter_upwards [T.ae_all_loss, h] with x hx he using (hx _).trans he.ge
  exact h.symm.trans ((integral_eq_zero_iff_of_nonneg_ae h' integrable_condExp).mp
    ((integral_condExp T.sub).trans T.saturate))

omit T [CompleteSpace E] [TopologicalSpace.SeparableSpace E] in
lemma at_min {a b : ℝ} {c x : E}
    (h : ∀ z, 0 ≤ loss a b c z) (hx : loss a b c x = 0) : c = b • x := by
  let d := c - b • x
  let t := (|b| + 1)⁻¹
  have ht : 0 < t := by unfold t; positivity
  have ht' : t * b < 1 := by
    have hb : b < |b| + 1 := (le_abs_self b).trans_lt (lt_add_one _)
    exact (mul_lt_mul_of_pos_left hb ht).trans_eq
      (inv_mul_cancel₀ (by positivity))
  have hdiff : loss a b c (x + t • d) - loss a b c x = t * (t*b - 2) * ‖d‖ ^ 2 := by
    have hsq : ‖d‖ ^ 2 = ⟪d, c⟫ - b * ⟪x, d⟫ := by
      rw [real_inner_comm d x, ← real_inner_smul_right, ← inner_sub_right]
      exact (real_inner_self_eq_norm_sq _).symm
    unfold loss
    rw [norm_add_sq_real, norm_smul, mul_pow, Real.norm_eq_abs, sq_abs,
      real_inner_smul_right, inner_add_left, real_inner_smul_left, hsq]
    ring
  rw [hx, sub_zero] at hdiff
  by_contra hne
  have hd : 0 < ‖d‖ := norm_pos_iff.mpr (sub_ne_zero.mpr hne)
  exact (h _).not_gt (hdiff.trans_lt (mul_neg_of_neg_of_pos
    (mul_neg_of_pos_of_neg ht (sub_neg.mpr (ht'.trans one_lt_two))) (sq_pos_of_pos hd)))

lemma ae_cal : μ[v | m] =ᵐ[μ] fun x ↦ μ[w | m] x • X x := by
  filter_upwards [T.ae_all_loss, T.ae_min_loss] with x hx hx' using at_min hx hx'

lemma cal {s : Set α} (hs : MeasurableSet[m] s) :
    ∫ x in s, v x ∂μ = ∫ x in s, w x • X x ∂μ := by
  have hi := (T.rw'.smul T.rx).int
  rw [← setIntegral_condExp T.sub T.rv.int hs, ← setIntegral_condExp T.sub hi hs]
  apply integral_congr_ae
  apply ae_restrict_of_ae
  exact T.ae_cal.trans (condExp_smul_of_aestronglyMeasurable_right
    T.rw'.int hi T.mx.aestronglyMeasurable).symm

lemma norm_cal (h : ∀ᵐ x ∂μ, 0 < w x) : ∀ᵐ x ∂μ, ‖X x‖ ^ 2 = ν x := by
  filter_upwards [T.ae_min_loss, T.ae_cal, cond_pos T.sub T.rw'.int h] with x hx hc hp
  rw [loss, hc, real_inner_smul_right, real_inner_self_eq_norm_sq] at hx
  apply mul_right_cancel₀ hp.ne'
  linear_combination -hx

end Tight
end

open HeckeWeil.AR
open scoped Quaternion

variable {B : Box} {L : Type*} [RankLat L] {C : Ctx B L} {O : Reading C}

lemma obs (O : Reading C) : O.D.Observable O.phase :=
  SyncProof.observable O.freq_access

variable {i : C.I} {e : ℝ}

lemma contrast_int (O : Reading C) (he : (C.dial i).Good B e) {s} (hs : MeasurableSet s) :
    O.contrast i e s = ∫ p in O.phase ⁻¹' s, O.V i e p ∂O.D.mass :=
  (int_V _ i e he ((obs O).accessible hs).represents).symm

lemma tight (he : (C.dial i).Good B e) (h : O.Positive i e) :
    Tight (MeasurableSpace.comap O.phase inferInstance)
      O.D.mass O.nu (O.weight (C.dial i) e) (O.V i e) (fun p ↦ Real.sqrt (O.nu p) • O.γ p) := by
  have hn : BRV O.D.mass O.nu := (rv_base _).map continuous_fst.rexp
  have hp : Measurable[MeasurableSpace.comap O.phase inferInstance] O.phase :=
    Measurable.of_comap_le le_rfl
  have hm : Measurable[MeasurableSpace.comap O.phase inferInstance] O.nu := hp.fst.exp
  exact {
    sub := O.measurable_phase.comap_le
    rn := hn
    rw' := (rv_base _).map (cW _ _)
    rv := rv_V ..
    rx := (hn.map Real.continuous_sqrt).smul (.of_bound O.measurable_γ.stronglyMeasurable O.bound)
    mn := hm.stronglyMeasurable
    mx := (hm.sqrt.smul hp.snd).stronglyMeasurable
    positive := by
      rintro _ ⟨s,hs,rfl⟩ y
      rw [← contrast_int O he hs]
      exact h s hs y
    saturate := O.residual he
  }

lemma unit (he : (C.dial i).Good B e) (h : O.Positive i e)
    (deep : (C.dial i).ell * B.h < e) : O.IsUnit := by
  have hp : ∀ᵐ p ∂O.D.mass, 0 < O.weight (C.dial i) e p :=
    O.ae_base.mono fun p hp ↦ pos_W _ _ (z := O.base p) he deep hp.2.2
  filter_upwards [(tight he h).norm_cal hp] with p hsq
  have hn : 0 < O.nu p := Real.exp_pos _
  rw [norm_smul, mul_pow, Real.norm_eq_abs, sq_abs, Real.sq_sqrt hn.le] at hsq
  refine (sq_eq_sq₀ (norm_nonneg _) zero_le_one).mp ?_
  rw [one_pow]
  exact mul_left_cancel₀ hn.ne' (by rw [hsq, mul_one])

lemma exists_reading (h : C.OK) : Nonempty (Reading C) := by
  obtain ⟨M⟩ := exists_meter h
  obtain ⟨d, e, hd, he, deep⟩ := SyncProof.exists_deep B
  exact exists_reading_of_deep M hd he deep

public theorem probability : Probability where
  exists_reading := exists_reading
  obs := obs
  sync hsync _ hs := SyncProof.sync hsync hs
  contrast he h s hs := (contrast_int _ he hs).trans ((tight he h).cal ⟨s,hs,rfl⟩)
  unit := unit

end OAI.NumberTheory.BSD.C07.Trial.ProbabilityProof
