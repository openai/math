module

public import OAI.NumberTheory.BirchSwinnertonDyer.BSD.P3.Det.Omega
public import OAI.NumberTheory.BirchSwinnertonDyer.BSD.P3.Jensen.Scalar.Scalar
import OAI.NumberTheory.BirchSwinnertonDyer.BSD.P3.Det.Semict
import OAI.NumberTheory.BirchSwinnertonDyer.BSD.P3.Jensen.Poisson.Poisson
import Mathlib.MeasureTheory.Measure.Haar.Unique


@[expose] public section

noncomputable section

namespace OAI.NumberTheory.BirchSwinnertonDyer.BSD.P3.Jensen.Wedge

open _root_.CategoryTheory CategoryTheory Filter MeasureTheory Metric Real Set
open scoped ENNReal Topology
open Vol Det Potential

universe u v

variable {x : ℝ} {H : ℝ → ℝ≥0∞}

def tail (H : ℝ → ℝ≥0∞) (x : ℝ) := ∫⁻ t in Ici x, H t

lemma tail_anti (H : ℝ → ℝ≥0∞) : Antitone (tail H) :=
  fun _ _ h ↦ lintegral_mono_set (Ici_subset_Ici.mpr h)

lemma tail_limit (h : tail H x < ∞) : Tendsto (tail H) atTop (𝓝 0) := by
  have hm t := (withDensity_apply (μ := volume) H (measurableSet_Ici (a := t)))
  have he : ⋂ t : ℝ, Ici t = ∅ := by
    refine eq_empty_of_forall_notMem fun t ht ↦ ?_
    exact (lt_add_one t).not_ge (mem_iInter.mp ht (t+1))
  have ht := tendsto_measure_iInter_atTop (μ := volume.withDensity H)
    (fun _ ↦ measurableSet_Ici.nullMeasurableSet)
    (fun _ _ h ↦ Ici_subset_Ici.mpr h)
    ⟨x, (lt_of_eq_of_lt (hm x) h).ne⟩
  rw [he, measure_empty] at ht
  exact ht.congr hm

/-- Integrable bound, only required on a tail. -/
structure Cap (H : ℝ → ℝ≥0∞) (x : ℝ) : Prop where
  pos : 0 < x
  meas : Measurable H
  anti : AntitoneOn H (Ici (x/2))
  finite : tail H (x/2) < ∞

namespace Cap

lemma mono (h : Cap H x) {y : ℝ} (hy : x ≤ y) : Cap H y :=
  let e : x/2 ≤ y/2 := by gcongr
  ⟨h.pos.trans_le hy, h.meas, h.anti.mono (Ici_subset_Ici.mpr e),
    (tail_anti H e).trans_lt h.finite⟩

lemma plateau (h : Cap H x) : ENNReal.ofReal x * H x ≤ 2 * tail H (x/2) := by
  have hx := h.pos
  rw [show ENNReal.ofReal x = 2 * volume (Icc (x/2) x) by
    rw [volume_Icc, ← ENNReal.ofReal_ofNat, ← ENNReal.ofReal_mul (by norm_num)]
    congr 1; ring, mul_assoc, mul_comm _ (H _), ← setLIntegral_const]
  refine mul_le_mul_right ((lintegral_mono_ae ?_).trans
    (lintegral_mono_set Icc_subset_Ici_self)) _
  exact (ae_restrict_mem measurableSet_Icc).mono fun _ ht ↦
    h.anti ht.1 (by simpa using show x/2 ≤ x by linarith) ht.2

lemma fin (h : Cap H x) : H x < ∞ := by
  have hf := h.plateau.trans_lt (ENNReal.mul_lt_top (by simp) h.finite)
  exact lt_top_iff_ne_top.mpr fun e ↦ hf.ne (by rw [e, ENNReal.mul_top
    (ENNReal.ofReal_pos.mpr h.pos).ne'])

lemma mul_limit (h : Cap H x) : Tendsto (fun t ↦ ENNReal.ofReal t * H t) atTop (𝓝 0) := by
  have ht : Tendsto (fun t : ℝ ↦ t/2) atTop atTop :=
    tendsto_id.atTop_div_const (by norm_num)
  have h₂ : Tendsto (fun t ↦ 2 * tail H (t/2)) atTop (𝓝 0) := by
    simpa using ENNReal.Tendsto.const_mul (a := 2) ((tail_limit h.finite).comp ht) (.inr (by simp))
  exact tendsto_of_tendsto_of_tendsto_of_le_of_le' tendsto_const_nhds h₂
    (Eventually.of_forall fun _ ↦ bot_le)
    ((eventually_ge_atTop x).mono fun _ ht ↦ (h.mono ht).plateau)

lemma limit (h : Cap H x) : Tendsto H atTop (𝓝 0) := by
  refine tendsto_of_tendsto_of_tendsto_of_le_of_le' tendsto_const_nhds h.mul_limit
    (Eventually.of_forall fun _ ↦ bot_le) ?_
  filter_upwards [eventually_ge_atTop 1] with t ht
  exact le_mul_of_one_le_left bot_le
    ((ENNReal.ofReal_one ▸ ENNReal.ofReal_le_ofReal ht))

lemma anti' (h : Cap H x) {s t : ℝ} (hx : x ≤ s) (ht : s ≤ t) : H t ≤ H s :=
  h.anti (mem_Ici.mpr (by linarith [h.pos])) (mem_Ici.mpr (by linarith [h.pos])) ht

lemma line (h : Cap H x) :
    ∫⁻ y, H ‖(⟨x,y⟩ : ℂ)‖ ≤ 6 * tail H (x/2) := by
  let m := (Icc (-x) x).indicator fun _ ↦ H x
  let g := (Ici x).indicator H
  have hm : Measurable m := measurable_const.indicator measurableSet_Icc
  have hg : Measurable g := h.meas.indicator measurableSet_Ici
  have hx := h.pos
  calc
    _ ≤ ∫⁻ y, m y + (g y + g (-y)) := lintegral_mono fun y ↦ by
      have hi : |y| ≤ ‖(⟨x,y⟩ : ℂ)‖ := Complex.abs_im_le_norm ⟨x,y⟩
      rcases le_total x y with h₁|h₁
      · refine le_trans ?_ (le_self_add.trans le_add_self)
        simpa [g, h₁] using h.anti' h₁ ((le_abs_self _).trans hi)
      rcases le_total x (-y) with h₂|h₂
      · refine le_trans ?_ (le_add_self.trans le_add_self)
        simpa [g, h₂] using h.anti' h₂ ((neg_le_abs _).trans hi)
      refine le_trans ?_ le_self_add
      simpa [m, h₁, neg_le.mpr h₂] using h.anti' le_rfl (Complex.re_le_norm ⟨x,y⟩)
    _ ≤ _ := by
      rw [lintegral_add_left hm, lintegral_add_left hg, lintegral_neg_eq_self (μ := volume) g,
        lintegral_indicator measurableSet_Icc, setLIntegral_const, volume_Icc,
        lintegral_indicator measurableSet_Ici, show x - -x = 2 * x by ring,
        ENNReal.ofReal_mul (by norm_num), ENNReal.ofReal_ofNat, mul_comm (H _), mul_assoc]
      have ht := tail_anti H (show x/2 ≤ x by linarith)
      refine (add_le_add (mul_le_mul_right h.plateau _) (add_le_add ht ht)).trans_eq ?_
      ring

end Cap

variable {P : Probe.{u}} [P.Saturated] {ι : Type v} {X : ι → Ban ℂ P}
  (f : ∀ i, ℂ → (X i ⟶ X i))

def logd (i : ι) (z : ℂ) := D (f i z)
def weight (z : ℂ) := ∑' i, omegaCost (f i z - 𝟙 _) 0
abbrev V (z : ℂ) := Scalar.total (logd f) z

def pert (i : ι) (a z : ℂ) := f i z - (f i a - 𝟙 _)

/-- Analytic inputs needed from recurrence. -/
structure Curve : Prop where
  pivot : ∀ i z, Pivot (f i z)
  sub : ∀ i, Subharmonic (logd f i)
  shifted : ∀ i a, Subharmonic fun z ↦ D (pert f i a z)

variable {f}

lemma le_weight (i : ι) (z : ℂ) : omegaCost (f i z - 𝟙 _) 0 ≤ weight f z :=
  ENNReal.le_tsum (f := fun j => omegaCost (f j z - 𝟙 _) 0) i

lemma weight_le {z : ℂ} {M : ℝ}
    (h : ∀ t, 0 ≤ t → (∑' i, ocost (f i z - 𝟙 _) (-t)) ≤ ENNReal.ofReal (M * exp (t/4))) :
    weight f z ≤ 7 * ENNReal.ofReal M := by
  unfold weight omegaCost
  rw [← dyadicSum_tsum]
  refine dyadicSum_growth_le fun r hr ↦ ?_
  simp_rw [zero_add]
  refine (h _ (log_nonneg hr)).trans_eq ?_
  rw [mul_comm M, ENNReal.ofReal_mul (exp_pos _).le, ← Det.Radius.root_exp,
    exp_log (by linarith)]

lemma meas_line (x : ℝ) : Measurable (fun y : ℝ ↦ (⟨x,y⟩ : ℂ)) :=
  Complex.measurableEquivRealProd.symm.measurable.comp
    ((measurable_const (a := x)).prodMk measurable_id)

namespace Curve

variable (hf : Curve f)
include hf

lemma meas [Countable ι] : Measurable (V f) :=
  Scalar.measurable_total fun i ↦ (hf.sub i).measurable

lemma positive (z : ℂ) : Scalar.pos (logd f) z ≤ 40 * weight f z := by
  rw [weight, ← ENNReal.tsum_mul_left]
  exact ENNReal.tsum_le_tsum fun i ↦ D_pos_le_omega (hf.pivot i z)

lemma pert_pivot (i : ι) (a z : ℂ) : Pivot (pert f i a z) := by
  rw [Pivot, pert, sub_right_comm]
  exact (hf.pivot i z).nuclear.sub (hf.pivot i a).nuclear

lemma pert_pos (i : ι) (a z : ℂ) :
    (D (pert f i a z)).toENNReal ≤ 80 * (weight f z + weight f a) := by
  refine (D_pos_le_omega (hf.pert_pivot i a z)).trans ?_
  rw [pert, sub_right_comm, sub_eq_add_neg _ (f i a - _),
    show (80 : ℝ≥0∞) = 40*2 by norm_num, mul_assoc]
  apply mul_le_mul_right
  refine (omegaCost_add ..).trans (mul_le_mul_right (add_le_add (le_weight i z) ?_) _)
  rw [omegaCost_neg]; exact le_weight i a

lemma limsup_pert {a : ℕ → ℂ} (ha : Tendsto (fun n ↦ weight f (a n)) atTop (𝓝 0))
    (i : ι) (z : ℂ) :
    limsup (fun n ↦ D (pert f i (a n) z)) atTop ≤ logd f i z := by
  refine (limsup_le_iff).mpr fun b hb ↦ D_usc_omega (hf.pivot i z)
    (Eventually.of_forall fun n ↦ hf.pert_pivot i (a n) z) ?_ hb
  refine tendsto_of_tendsto_of_tendsto_of_le_of_le tendsto_const_nhds ha
    (fun _ ↦ bot_le) fun n ↦ ?_
  rw [pert, sub_sub_cancel_left, omegaCost_neg]
  exact le_weight i _

variable {φ : ℂ → ℂ} (hm : Measurable φ)
  (ha : AnalyticOnNhd ℂ φ {z | x ≤ z.re})
  (hc : Cap H x) (hb : ∀ z : ℂ, x ≤ z.re → weight f (φ z) ≤ H ‖z‖)

open Poisson
include hm ha hc hb

private lemma kernel {r : ℝ} (hr : 0 < r) (i : ι) :
    Nonloss (fun y ↦ D (pert f i (φ (x+r)) (φ ⟨x,y⟩))) (K r) := by
  have hx (z : ℂ) (hz : x ≤ z.re) : weight f (φ z) ≤ H x :=
    (hb z hz).trans (hc.anti' le_rfl (hz.trans (Complex.re_le_norm _)))
  refine inequality hr (hf.shifted i _) hm ha ?_
    (ENNReal.mul_lt_top (by simp : (80:ℝ≥0∞) < ∞)
      (ENNReal.add_lt_top.mpr ⟨hc.fin, hc.fin⟩)) ?_
  · simp [pert]
  · intro z hz
    exact (hf.pert_pos ..).trans
      (mul_le_mul_right (add_le_add (hx z hz) (hx _ (by simpa using hr.le))) _)

lemma no_loss (i : ι) :
    (∫⁻ y, (-logd f i (φ ⟨x,y⟩)).toENNReal) ≤ ∫⁻ y, (logd f i (φ ⟨x,y⟩)).toENNReal := by
  -- Let R=x+r tend to infinity.
  let r (n : ℕ) := (n:ℝ) + 1
  let R n := x + r n
  let a n := φ (x + (r n:ℂ))
  have hr (n : ℕ) : 0 < r n := by unfold r; positivity
  have ha' (n) : weight f (a n) ≤ H (R n) := by
    have h: x ≤ (R n) := le_add_of_nonneg_right (hr n).le
    unfold a
    rw [← Complex.ofReal_add]
    change weight f (φ (R n)) ≤ _
    simpa [abs_of_pos (hc.pos.trans_le h)] using hb (R n) h
  have tr : Tendsto r atTop atTop :=
    tendsto_atTop_add_const_right _ _ tendsto_natCast_atTop_atTop
  have tR : Tendsto R atTop atTop := tendsto_atTop_add_const_left _ _ tr
  have hw : Tendsto (fun n ↦ weight f (a n)) atTop (𝓝 0) :=
    tendsto_of_tendsto_of_tendsto_of_le_of_le tendsto_const_nhds (hc.limit.comp tR)
      (fun _ ↦ bot_le) ha'
  have hp := meas_line x
  have h80 : (80:ℝ≥0∞) < ∞ := by simp
  suffices Nonloss (fun y ↦ logd f i (φ ⟨x,y⟩)) (fun _ ↦ 1) by simpa [Nonloss]
  refine nonloss_limit
    (f := fun n y ↦ D (pert f i (a n) (φ ⟨x,y⟩)))
    (fun n ↦ (hf.shifted i _).measurable.comp (hm.comp hp))
    (fun n ↦ measurable_K (r n))
    (fun n ↦ hf.kernel hm ha hc hb (hr n) i)
    (fun y ↦ hf.limsup_pert hw i _) (fun _ ↦ ⟨zero_lt_one, ENNReal.one_lt_top⟩)
    (fun y ↦ (tendsto_K y).comp tr)
    (M := fun y ↦ 80 * H ‖(⟨x,y⟩ : ℂ)‖) ((hc.meas.comp hp.norm).const_mul _) ?_
    (e := fun n y ↦ 80 * (K (r n) y * H (R n))) ?_ ?_
  · rw [lintegral_const_mul' _ _ h80.ne]
    exact ENNReal.mul_lt_top h80 (hc.line.trans_lt (ENNReal.mul_lt_top (by simp) hc.finite))
  · -- Integrated error ≤ 80π r H(R).
    have ht : Tendsto (fun n ↦ (80 * ENNReal.ofReal π) *
        (ENNReal.ofReal (R n) * H (R n))) atTop (𝓝 0) := by
      simpa using ENNReal.Tendsto.const_mul (hc.mul_limit.comp tR)
        (.inr (ENNReal.mul_lt_top h80 (ENNReal.ofReal_lt_top (r := π))).ne)
    refine tendsto_of_tendsto_of_tendsto_of_le_of_le tendsto_const_nhds ht
      (fun _ ↦ bot_le) fun n ↦ ?_
    rw [lintegral_const_mul' _ _ h80.ne, lintegral_mul_const _ (measurable_K _),
      lintegral_K (hr n), ENNReal.ofReal_mul pi_pos.le, mul_assoc, mul_assoc]
    gcongr
    exact le_add_of_nonneg_left hc.pos.le
  · intro n y
    refine (mul_le_mul_right (hf.pert_pos ..) _).trans ?_
    rw [mul_left_comm _ 80, ← mul_add, mul_add (K ..)]
    exact mul_le_mul_right (add_le_add
      ((mul_le_of_le_one_left bot_le (K_le_one ..)).trans (hb ⟨x,y⟩ le_rfl))
      (mul_le_mul_right (ha' n) _)) _

variable [Countable ι]

/-- Vertical estimate by H on that line. -/
lemma line :
    (∫⁻ y, V f (φ ⟨x,y⟩)) ≤ 80 * ∫⁻ y, H ‖(⟨x,y⟩ : ℂ)‖ := by
  let U i y := logd f i (φ ⟨x,y⟩)
  have hu i : Measurable (U i) :=
    (hf.sub i).measurable.comp (hm.comp (meas_line x))
  change (∫⁻ y, ∑' i, (U i y).abs) ≤ _
  simp_rw [abs_eq_add]
  calc
    _ ≤ 2 * ∫⁻ y, ∑' i, (U i y).toENNReal := by
      have hm' i : Measurable (fun y ↦ (U i y).toENNReal + (-U i y).toENNReal) :=
        (hu i).ereal_toENNReal.add (hu i).neg.ereal_toENNReal
      rw [lintegral_tsum (fun i ↦ (hm' i).aemeasurable),
        lintegral_tsum (fun i ↦ (hu i).ereal_toENNReal.aemeasurable),
        ← ENNReal.tsum_mul_left]
      refine ENNReal.tsum_le_tsum fun i ↦ ?_
      rw [lintegral_add_left (hu i).ereal_toENNReal, two_mul]
      exact add_le_add le_rfl (hf.no_loss hm ha hc hb i)
    _ ≤ _ := by
      rw [show (80 : ℝ≥0∞) = 2 * 40 by norm_num, mul_assoc,
        ← lintegral_const_mul' _ _ (by simp : (40:ℝ≥0∞) ≠ ∞)]
      exact mul_le_mul_right (lintegral_mono fun y ↦ (hf.positive _).trans
        (mul_le_mul_right (hb ⟨x,y⟩ le_rfl) _)) _

omit [Countable ι] hf hm ha hc hb in
lemma lintegral_vertical {g : ℂ → ℝ≥0∞} (hg : Measurable g) {s : Set ℝ} (hs : MeasurableSet s) :
    ∫⁻ z in Complex.re ⁻¹' s, g z = ∫⁻ x in s, ∫⁻ y, g ⟨x,y⟩ := by
  have hm := Complex.volume_preserving_equiv_real_prod.symm
  rw [← hm.setLIntegral_comp_preimage (hs.preimage Complex.continuous_re.measurable) hg]
  change ∫⁻ z in Prod.fst ⁻¹' s, g _ = _
  rw [← prod_univ, Measure.volume_eq_prod, ← Measure.prod_restrict, Measure.restrict_univ]
  exact lintegral_prod _ (hg.comp hm.measurable).aemeasurable

/-- Integrate over a vertical strip. -/
lemma slab (y : ℝ) :
    (∫⁻ z in Complex.re ⁻¹' Icc x y, V f (φ z)) ≤
      ENNReal.ofReal (y-x) * (480 * tail H (x/2)) := by
  rw [lintegral_vertical (g := fun z ↦ V f (φ z)) (hf.meas.comp hm) measurableSet_Icc,
    ← volume_Icc, mul_comm (volume _), ← setLIntegral_const]
  refine lintegral_mono_ae ((ae_restrict_mem measurableSet_Icc).mono fun s hs ↦ ?_)
  have hc' := hc.mono hs.1
  refine (hf.line hm (ha.mono (fun _ h ↦ hs.1.trans h)) hc'
    (fun z h ↦ hb z (hs.1.trans h))).trans ?_
  rw [show (480:ℝ≥0∞) = 80*6 by norm_num, mul_assoc]
  exact mul_le_mul_right (hc'.line.trans (mul_le_mul_right
    (tail_anti H ((div_le_div_iff_of_pos_right (by norm_num)).mpr hs.1)) _)) _

end Curve
end OAI.NumberTheory.BirchSwinnertonDyer.BSD.P3.Jensen.Wedge
