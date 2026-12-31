module
public import OAI.Analysis.Volterra.Equation
import Mathlib.Analysis.SpecialFunctions.Integrals.Basic

/-! # The Duhamel integral
Includes measurability for composition with Carathéodory functions,
on-ball and clipping estimates for the nonlinearity, and continuity
of Duhamel terms (a tail estimate vs dominated convergence away
from the singularity).
-/

open scoped OAI.Analysis.NormEstimates

namespace OAI.Analysis

@[expose] public section
noncomputable section

open scoped NormEstimates.FastNormed
open Set _root_.MeasureTheory Filter Topology

namespace Volterra

/-- Measurability of compositions with a Carathéodory function. -/
theorem aeStrong_apply {α β γ : Type*} [MeasurableSpace α]
    [TopologicalSpace β] [MetricSpace γ] {μ : Measure α}
    {f : α → β} {F : α → β → γ}
    (hf : AEStronglyMeasurable f μ)
    (hm : ∀ x, AEStronglyMeasurable (fun s => F s x) μ)
    (hc : ∀ᵐ s ∂μ, Continuous (F s)) :
    AEStronglyMeasurable (fun s => F s (f s)) μ := by
  obtain ⟨g, ⟨φ, hφ⟩, hfg⟩ := hf
  have aux (ψ : SimpleFunc α β) : AEStronglyMeasurable (fun s => F s (ψ s)) μ := by
    let A (x : range ψ) := {s | ψ s = x}
    have hA' : univ = ⋃ x, A x :=
      (eq_univ_of_forall fun s => mem_iUnion.mpr ⟨⟨ψ s, mem_range_self s⟩, rfl⟩).symm
    have : Finite (range ψ) := ψ.finite_range
    rw [← Measure.restrict_univ (μ := μ), hA', aestronglyMeasurable_iUnion_iff]
    intro x
    apply (hm x).restrict.congr
    have hA : MeasurableSet (A x) := ψ.measurableSet_fiber _
    exact (ae_restrict_mem hA).mono fun s hs => congrArg (F s) (Eq.symm hs)
  apply aestronglyMeasurable_of_tendsto_ae atTop (fun n => aux (φ n))
  filter_upwards [hfg, hc] with s he hs
  rw [he]
  exact hs.continuousAt.tendsto.comp (hφ s)

variable {X Y : Type} [NormedAddCommGroup X] [NormedAddCommGroup Y]
variable {a b t B C L M p : ℝ}
variable {N : ℝ → X → Y} {u v w : ℝ → X}

/-! ## Elementary bounds -/

theorem Bound.nonneg (hu : Bound a b B u) (hab : a ≤ b) : 0 ≤ B :=
  le_trans (norm_nonneg _) (hu (left_mem_Icc.mpr hab))

theorem Bound.add (hu : Bound a b B u) (hv : Bound a b C v) :
    Bound a b (B + C) (u + v) :=
  fun _ ht => (norm_add_le _ _).trans (add_le_add (hu ht) (hv ht))

theorem Bound.sub (hu : Bound a b B u) (hv : Bound a b C v) :
    Bound a b (B + C) (u - v) :=
  fun _ ht => (norm_sub_le _ _).trans (add_le_add (hu ht) (hv ht))

theorem Bound.congr (hu : Bound a b B u) (h : EqOn v u (Icc a b)) :
    Bound a b B v :=
  fun _ ht => (congrArg norm (h ht)).trans_le (hu ht)

theorem bound_const {x : X} (h : ‖x‖ ≤ B) : Bound a b B (fun _ => x) :=
  fun _ _ => h

theorem Traj.bdd_nonneg (h : Traj a b u) : ∃ B, 0 ≤ B ∧ Bound a b B u := by
  obtain ⟨B, hB⟩ := h.bdd
  exact ⟨max 0 B, le_max_left .., hB.weaken (le_max_right ..)⟩

theorem traj_const (x : X) : Traj a b (fun _ => x) :=
  Traj.of_continuousOn continuousOn_const

theorem Traj.add (hu : Traj a b u) (hv : Traj a b v) : Traj a b (u + v) := by
  obtain ⟨B, hB⟩ := hu.bdd
  obtain ⟨C, hC⟩ := hv.bdd
  exact ⟨hu.cont.add hv.cont, _, hB.add hC⟩

theorem Traj.congr (hu : Traj a b u) (h : EqOn v u (Icc a b)) :
    Traj a b v :=
  ⟨hu.cont.congr (h.mono Ioc_subset_Icc_self), hu.bdd.imp fun _ hub => hub.congr h⟩

theorem Traj.aestronglyMeasurable (hu : Traj a b u) :
    AEStronglyMeasurable u (volume.restrict (Icc a b)) := by
  rw [← Measure.restrict_congr_set Ioc_ae_eq_Icc]
  exact hu.cont.aestronglyMeasurable measurableSet_Ioc

theorem NonlinBall.bound (h : NonlinBall a b B L N)
    (ht : t ∈ Icc a b) {x : X} (hx : ‖x‖ ≤ B) : ‖N t x‖ ≤ L * B + L := by
  calc
    _ ≤ ‖N t x - N t 0‖ + ‖N t 0‖ := norm_le_norm_sub_add ..
    _ ≤ _ := by
      refine add_le_add ?_ (h.zero ht)
      refine (h.lip ht hx (by simpa using (norm_nonneg _).trans hx)).trans ?_
      rw [sub_zero]
      exact mul_le_mul_of_nonneg_left hx h.nonneg

theorem NonlinBall.bound_comp (h : NonlinBall a b B L N)
    (hu : Bound a b B u) : Bound a b (L * B + L) (fun t => N t (u t)) :=
  fun _ ht => h.bound ht (hu ht)

/-! ## Quadratic nonlinearities -/

section

variable {Z : Type} [NormedAddCommGroup Z]
variable {𝕜 : Type} [NontriviallyNormedField 𝕜]
  [NormedSpace 𝕜 X] [NormedSpace 𝕜 Y] [NormedSpace 𝕜 Z]

theorem bilinear_sub_le (P : X →L[𝕜] Y →L[𝕜] Z) (x x') (y y') :
    ‖P x y - P x' y'‖ ≤ ‖P‖ * ‖x‖ * ‖y - y'‖ + ‖P‖ * ‖x - x'‖ * ‖y'‖ := by
  refine (norm_sub_le_norm_sub_add_norm_sub _ (P x y') _).trans ?_
  rw [← map_sub, ← sub_apply, ← map_sub]
  exact add_le_add (P.le_opNorm₂ ..) (P.le_opNorm₂ ..)

theorem quadraticBall (a b : ℝ) (P : X →L[𝕜] X →L[𝕜] Y) (hB : 0 ≤ B) :
    NonlinBall a b B (‖P‖ * (2 * B)) (fun _ x => P x x) := by
  refine ⟨by positivity, fun _ => aestronglyMeasurable_const, ?_, ?_⟩
  · intro t ht
    rw [map_zero, norm_zero]
    positivity
  · intro t ht x x' hx hx'
    calc
      _ ≤ _ := bilinear_sub_le P _ _ _ _
      _ ≤ ‖P‖ * B * ‖x - x'‖ + ‖P‖ * ‖x - x'‖ * B := by gcongr
      _ = _ := by ring

theorem quadraticOn (a b : ℝ) (P : X →L[𝕜] X →L[𝕜] Y) :
    NonlinOn a b (fun _ x => P x x) :=
  fun _ hB => ⟨_, quadraticBall a b P hB⟩

end

/-! ## Radial clipping -/

section Clip

variable [NormedSpace ℝ X]

/-- Radial truncation; used to extend a Lipschitz nonlinearity from a ball. -/
def clip (B : ℝ) (x : X) : X := (B / max B ‖x‖) • x

theorem clip_eq {x : X} (hx : ‖x‖ ≤ B) : clip B x = x := by
  rcases ((norm_nonneg _).trans hx).eq_or_lt with rfl | h
  · simp [clip, norm_le_zero_iff.mp hx]
  simp [clip, max_eq_left hx, h.ne']

theorem clip_le (hB : 0 ≤ B) (x : X) : ‖clip B x‖ ≤ B := by
  rcases hB.eq_or_lt with rfl | hB
  · simp [clip]
  have hm := hB.trans_le (le_max_left B ‖x‖)
  rw [clip, norm_smul, Real.norm_eq_abs, abs_of_pos (div_pos hB hm),
    div_mul_eq_mul_div, div_le_iff₀ hm]
  exact mul_le_mul_of_nonneg_left (le_max_right ..) hB.le

theorem clip_lip (hB : 0 ≤ B) (x y : X) :
    ‖clip B x - clip B y‖ ≤ 2 * ‖x - y‖ := by
  rcases hB.eq_or_lt with rfl | hp
  · simp [clip]
  let d (z : X) := max B ‖z‖
  have hd (z) : B ≤ d z := le_max_left ..
  have hd' (z) : d z • clip B z = B • z := by
    change d z • ((B / d z) • z) = _
    rw [smul_smul, mul_comm (d z), div_mul_cancel₀ _ (hp.trans_le (hd z)).ne']
  have hl : |d y - d x| ≤ ‖x - y‖ := by
    rw [abs_sub_comm]
    exact (abs_max_sub_max_le_max ..).trans
      (max_le (by simp) (abs_norm_sub_norm_le ..))
  apply le_of_mul_le_mul_left _ (hp.trans_le (hd x))
  calc
    _ = ‖d x • (clip B x - clip B y)‖ := by
      rw [norm_smul, Real.norm_eq_abs, abs_of_pos (hp.trans_le (hd x))]
    _ = ‖B • (x - y) + (d y - d x) • clip B y‖ := by
      rw [smul_sub, smul_sub, sub_smul, hd', hd', ← add_sub_assoc, sub_add_cancel]
    _ ≤ B * ‖x - y‖ + ‖x - y‖ * B := by
      apply (norm_add_le ..).trans
      rw [norm_smul, norm_smul, Real.norm_eq_abs, Real.norm_eq_abs, abs_of_pos hp]
      gcongr
      exact clip_le hB y
    _ = B * (2 * ‖x - y‖) := by ring
    _ ≤ _ := mul_le_mul_of_nonneg_right (hd _) (by positivity)

theorem NonlinBall.lip_clip (h : NonlinBall a b B L N) (hB : 0 ≤ B)
    (ht : t ∈ Icc a b) (x y : X) :
    ‖N t (clip B x) - N t (clip B y)‖ ≤ (L * 2) * ‖x - y‖ := by
  refine (h.lip ht (clip_le hB _) (clip_le hB _)).trans ?_
  rw [mul_assoc]
  exact mul_le_mul_of_nonneg_left (clip_lip hB ..) h.nonneg

theorem NonlinBall.meas_comp (h : NonlinBall a b B L N)
    (hm : AEStronglyMeasurable u (volume.restrict (Icc a b))) (hu : Bound a b B u) :
    AEStronglyMeasurable (fun t => N t (u t)) (volume.restrict (Icc a b)) := by
  have : AEStronglyMeasurable (fun t => N t (clip B (u t))) (volume.restrict (Icc a b)) := by
    refine aeStrong_apply (F := fun t x => N t (clip B x)) hm (fun x => h.meas _) ?_
    filter_upwards [ae_restrict_mem measurableSet_Icc] with t ht
    have hB := hu.nonneg (ht.1.trans ht.2)
    refine (LipschitzWith.of_dist_le_mul
      (K := ⟨L * 2, mul_nonneg h.nonneg (by norm_num)⟩) ?_).continuous
    intro x y
    rw [dist_eq_norm, dist_eq_norm]
    exact h.lip_clip hB ht x y
  refine this.congr ?_
  filter_upwards [ae_restrict_mem measurableSet_Icc] with t ht
  exact congrArg (N t) (clip_eq (hu ht))

theorem NonlinOn.comp (h : NonlinOn a b N) (hu : Traj a b u) :
    AEStronglyMeasurable (fun t => N t (u t)) (volume.restrict (Icc a b)) ∧
    ∃ B, Bound a b B (fun t => N t (u t)) := by
  obtain ⟨B, hB, hub⟩ := hu.bdd_nonneg
  obtain ⟨_, hL⟩ := h B hB
  exact ⟨hL.meas_comp hu.aestronglyMeasurable hub, _, hL.bound_comp hub⟩

end Clip

/-! ## Power majorant -/

section Majorant

open intervalIntegral

theorem majorant_nonneg (hM : 0 ≤ M) (hab : a ≤ b) : 0 ≤ M * (b - a) ^ p :=
  mul_nonneg hM (Real.rpow_nonneg (sub_nonneg.mpr hab) _)

theorem majorant_integrable (hp : -1 < p) (M a b t : ℝ) :
    IntervalIntegrable (fun s => M * (t - s) ^ p) volume a b := by
  refine IntervalIntegrable.const_mul ?_ _
  simpa only [sub_sub_cancel] using
    (intervalIntegrable_rpow' (a := t - a) (b := t - b) hp).comp_sub_left t

theorem integral_majorant (hp : -1 < p) (M a t : ℝ) :
    ∫ s in a..t, M * (t - s) ^ p = cost M p (t - a) := by
  have hp' := neg_lt_iff_pos_add.mp hp
  rw [intervalIntegral.integral_const_mul, integral_comp_sub_left (fun x => x ^ p),
    integral_rpow (Or.inl hp), sub_self, Real.zero_rpow hp'.ne', sub_zero]
  rfl

theorem cost_neg_half (C t : ℝ) : cost C (-(1/2)) t = C * (2 * Real.sqrt t) := by
  unfold cost
  rw [show (-(1/2) + 1 : ℝ) = 1/2 by norm_num, Real.sqrt_eq_rpow]
  ring

theorem cost_zero (hp : -1 < p) (M : ℝ) : cost M p 0 = 0 := by
  simp [cost, Real.zero_rpow (neg_lt_iff_pos_add.mp hp).ne']

theorem continuous_cost (hp : -1 < p) (M : ℝ) : Continuous (cost M p) :=
  continuous_const.mul <|
    (continuous_id'.rpow_const fun _ => Or.inr (neg_lt_iff_pos_add.mp hp).le).div_const _

theorem cost_mono (hM : 0 ≤ M) (hp : -1 < p) (ha : 0 ≤ a) (hab : a ≤ b) :
    cost M p a ≤ cost M p b := by
  unfold cost
  have hp' := neg_lt_iff_pos_add.mp hp
  gcongr

theorem cost_nonneg (hM : 0 ≤ M) (hp : -1 < p) (ha : 0 ≤ a) : 0 ≤ cost M p a :=
  (cost_zero hp M).symm.trans_le (cost_mono hM hp le_rfl ha)

theorem ae_restrict_Ioo (a b : ℝ) : ∀ᵐ s ∂(volume.restrict (Ioc a b)), s ∈ Ioo a b := by
  rw [← Measure.restrict_congr_set Ioo_ae_eq_Ioc]
  exact ae_restrict_mem measurableSet_Ioo

variable [NormedSpace ℝ X]

theorem integral_congr_Ioo (hab : a ≤ b) (h : EqOn u v (Ioo a b)) :
    ∫ s in a..b, u s = ∫ s in a..b, v s := by
  rw [integral_of_le hab, integral_of_le hab]
  exact MeasureTheory.integral_congr_ae ((ae_restrict_Ioo ..).mono fun _ hs => h hs)

theorem norm_integral_le_Ioo (hab : a ≤ b) {g : ℝ → ℝ}
    (hg : IntervalIntegrable g volume a b)
    (h : ∀ s ∈ Ioo a b, ‖u s‖ ≤ g s) :
    ‖∫ s in a..b, u s‖ ≤ ∫ s in a..b, g s := by
  rw [integral_of_le hab, integral_of_le hab]
  exact MeasureTheory.norm_integral_le_of_norm_le hg.1 ((ae_restrict_Ioo ..).mono h)

theorem norm_integral_le_cost (hp : -1 < p) (hat : a ≤ t)
    (h : ∀ s ∈ Ioo a t, ‖u s‖ ≤ M * (t - s) ^ p * B) :
    ‖∫ s in a..t, u s‖ ≤ cost M p (t - a) * B := by
  rw [← integral_majorant hp, ← intervalIntegral.integral_mul_const]
  exact norm_integral_le_Ioo hat ((majorant_integrable hp ..).mul_const _) h

theorem norm_integral_le_cost_of_mem (hp : -1 < p) (ht : t ∈ Icc a b)
    (hM : 0 ≤ M) (hB : 0 ≤ B)
    (h : ∀ s ∈ Ioo a t, ‖u s‖ ≤ M * (t - s) ^ p * B) :
    ‖∫ s in a..t, u s‖ ≤ cost M p (b - a) * B :=
  (norm_integral_le_cost hp ht.1 h).trans (mul_le_mul_of_nonneg_right
    (cost_mono hM hp (sub_nonneg.mpr ht.1) (sub_le_sub_right ht.2 a)) hB)

end Majorant

variable [NormedSpace ℝ X] [NormedSpace ℝ Y] {K : ℝ → ℝ → Y →L[ℝ] X}

/-! ## Duhamel estimates and continuity -/

variable {f : ℝ → Y}

theorem KernelOn.le (hK : KernelOn a b M p K)
    {s} (hs : a ≤ s) (hst : s < t) (ht : t ≤ b)
    {y : Y} (hy : ‖y‖ ≤ B) : ‖K t s y‖ ≤ M * (t - s) ^ p * B :=
  ((K t s).le_opNorm _).trans
    (mul_le_mul (hK.bound hs hst ht) hy (norm_nonneg _) (majorant_nonneg hK.nonneg hst.le))

theorem KernelOn.le' (hK : KernelOn a b M p K) (hB : Bound a b B f)
    (ht : t ∈ Icc a b) (s) (hs : s ∈ Ioo a t) :
    ‖K t s (f s)‖ ≤ M * (t - s) ^ p * B :=
  hK.le hs.1.le hs.2 ht.2 (hB ⟨hs.1.le, hs.2.le.trans ht.2⟩)

theorem KernelOn.norm_duhamel_le (hK : KernelOn a b M p K) (hB : Bound a b B f)
    (ht : t ∈ Icc a b) :
    ‖duhamel a K f t‖ ≤ cost M p (t - a) * B :=
  norm_integral_le_cost hK.order ht.1 (hK.le' hB ht)

/-- No measurability needed; a non-integrable Duhamel term is zero by convention. -/
theorem KernelOn.bound_duhamel (hK : KernelOn a b M p K) {f : ℝ → Y}
    (hB : Bound a b B f) :
    Bound a b (cost M p (b - a) * B) (duhamel a K f) := by
  intro t ht
  exact norm_integral_le_cost_of_mem hK.order ht hK.nonneg (hB.nonneg (ht.1.trans ht.2))
    (hK.le' hB ht)

theorem KernelOn.integrable_of_bound (hK : KernelOn a b M p K)
    (hmeas : AEStronglyMeasurable f (volume.restrict (Icc a b)))
    (ht : t ∈ Icc a b) {g : ℝ → ℝ}
    (hg : IntervalIntegrable g volume a t) (h : ∀ s ∈ Ioo a t, ‖K t s (f s)‖ ≤ g s) :
    IntervalIntegrable (fun s => K t s (f s)) volume a t := by
  have hm (y) : AEStronglyMeasurable (fun s => K t s y) (volume.restrict (Ioc a t)) := by
    rw [← Measure.restrict_congr_set Ioo_ae_eq_Ioc]
    refine ContinuousOn.aestronglyMeasurable ?_ measurableSet_Ioo
    exact (hK.cont y).comp (continuousOn_const.prodMk continuousOn_id)
      (fun _ hs => ⟨hs.1.le, hs.2, ht.2⟩)
  rw [intervalIntegrable_iff_integrableOn_Ioc_of_le ht.1]
  refine Integrable.mono' hg.1 ?_ ((ae_restrict_Ioo ..).mono h)
  exact aeStrong_apply (hmeas.mono_set (Ioc_subset_Icc_self.trans (Icc_subset_Icc_right ht.2)))
    hm (Eventually.of_forall fun s => (K t s).continuous)

/-- Duhamel integrability. -/
theorem KernelOn.integrable (hK : KernelOn a b M p K) {f : ℝ → Y}
    (hmeas : AEStronglyMeasurable f (volume.restrict (Icc a b))) (hB : Bound a b B f)
    {t} (ht : t ∈ Icc a b) :
    IntervalIntegrable (fun s => K t s (f s)) volume a t :=
  hK.integrable_of_bound hmeas ht ((majorant_integrable hK.order ..).mul_const _) (hK.le' hB ht)

theorem duhamel_split (hi : IntervalIntegrable (fun s => K t s (f s)) volume a t)
    {c} (hac : a ≤ c) (hct : c ≤ t) :
    duhamel a K f t =
      (∫ s in a..c, K t s (f s)) + duhamel c K f t := by
  have hat := hac.trans hct
  exact (intervalIntegral.integral_add_adjacent_intervals
    (hi.mono_set (by simpa [hac, hat] using Icc_subset_Icc_right hct))
    (hi.mono_set (by simpa [hct, hat] using Icc_subset_Icc_left hac))).symm

theorem KernelOn.split (hK : KernelOn a b M p K)
    (hm : AEStronglyMeasurable f (volume.restrict (Icc a b))) (hB : Bound a b B f)
    {c} (hac : a ≤ c) (hct : c ≤ t) (htb : t ≤ b) :
    duhamel a K f t =
      (∫ s in a..c, K t s (f s)) + duhamel c K f t :=
  duhamel_split (hK.integrable hm hB ⟨hac.trans hct, htb⟩) hac hct

section

variable (hK : KernelOn a b M p K) (hf : IntegrableOn f (Icc a b))
    (hi : ∀ t ∈ Icc a b, IntervalIntegrable (fun s => K t s (f s)) volume a t)
include hK hf hi

/-- Continuity away from the end of integration. -/
private theorem KernelOn.cont_head {c d} (hac : a ≤ c) (hcd : c < d) (hdb : d ≤ b) :
    ContinuousOn (fun r => ∫ s in a..c, K r s (f s)) (Icc d b) := by
  have hcont : ContinuousOn (fun x => M * x ^ p) (Icc (d - c) (b - a)) :=
    continuousOn_const.mul <| continuousOn_id.rpow_const fun x hx =>
      Or.inl (((sub_pos.mpr hcd).trans_le hx.1).ne')
  obtain ⟨D, hD⟩ := isCompact_Icc.bddAbove_image hcont
  have hsub : Ioc a c ⊆ Icc a b := Ioc_subset_Icc_self.trans (Icc_subset_Icc_right (hcd.le.trans hdb))
  simp only [intervalIntegral.integral_of_le hac]
  refine continuousOn_of_dominated ?_ ?_ ((hf.mono_set hsub).norm.const_mul D) ?_
  · exact fun r hr => (hi r ⟨hac.trans (hcd.le.trans hr.1), hr.2⟩).1.aestronglyMeasurable.mono_set
      (Ioc_subset_Ioc_right (hcd.le.trans hr.1))
  · exact fun r hr => (ae_restrict_Ioo ..).mono fun s hs =>
      (hK.le hs.1.le (hs.2.trans_le (hcd.le.trans hr.1)) hr.2 le_rfl).trans
        (mul_le_mul_of_nonneg_right (hD (mem_image_of_mem _
          ⟨sub_le_sub hr.1 hs.2.le, sub_le_sub hr.2 hs.1.le⟩)) (norm_nonneg _))
  · exact (ae_restrict_Ioo ..).mono fun s hs => (hK.cont _).comp
      (continuousOn_id.prodMk continuousOn_const)
      (fun _ hr => ⟨hs.1.le, hs.2.trans_le (hcd.le.trans hr.1), hr.2⟩)

/-- Continuity at positive times given an integrable source, Duhamel
integrability and a tail bound. -/
theorem KernelOn.duhamel_continuousWithinAt {z} (hB : Bound z b B f)
    (haz : a ≤ z) (hzt : z < t) (htb : t ≤ b) :
    ContinuousWithinAt (duhamel a K f) (Icc a b) t := by
  refine continuousWithinAt_of_locally_uniform_approx_of_continuousWithinAt ⟨haz.trans hzt.le, htb⟩ ?_
  intro U hU
  obtain ⟨ε, hε, hsub⟩ := Metric.mem_uniformity_dist.mp hU
  have small : ∀ᶠ x in 𝓝 t ×ˢ 𝓝 t, cost M p (x.2 - x.1) * B < ε := by
    rw [← nhds_prod_eq]
    refine (((continuous_cost hK.order M).comp' (continuous_snd.sub continuous_fst)).mul
      continuous_const).continuousAt.eventually (gt_mem_nhds ?_)
    simpa [cost_zero hK.order]
  -- Cut the integral just short of t. The remaining short tail is small,
  -- uniformly for endpoints r near t.
  obtain ⟨c, hct, hc, hzc⟩ := ((frequently_lt_nhds t).and_eventually
    (small.curry.and (lt_mem_nhds hzt))).exists
  have hac := haz.trans hzc.le
  obtain ⟨d, hcd, hdt⟩ := exists_between hct
  have mem : Icc d b ∈ 𝓝[Icc a b] t :=
    (eventually_mem_nhdsWithin.and (mem_nhdsWithin_of_mem_nhds (le_mem_nhds hdt))).mono
      (fun _ h => ⟨h.2, h.1.2⟩)
  have head := hK.cont_head hf hi hac hcd (hdt.le.trans htb) t ⟨hdt.le, htb⟩
  refine ⟨_, inter_mem mem (mem_nhdsWithin_of_mem_nhds hc), _, head.mono_of_mem_nhdsWithin mem, ?_⟩
  rintro r ⟨hr, hsmall⟩
  have hcr := hcd.le.trans hr.1
  apply hsub
  rw [duhamel_split (hi r ⟨hac.trans hcr, hr.2⟩) hac hcr, dist_eq_norm, add_sub_cancel_left]
  exact ((hK.mono hac le_rfl).norm_duhamel_le (hB.mono hzc.le le_rfl) ⟨hcr, hr.2⟩).trans_lt hsmall

end

theorem KernelOn.duhamel_continuousOn (hK : KernelOn a b M p K) {f : ℝ → Y}
    (hmeas : AEStronglyMeasurable f (volume.restrict (Icc a b))) (hB : Bound a b B f) :
    ContinuousOn (duhamel a K f) (Icc a b) := by
  intro t ht
  rcases ht.1.eq_or_lt with rfl | h
  · rw [ContinuousWithinAt, duhamel_self]
    have lim : ContinuousWithinAt (fun r => cost M p (r - a) * B) (Icc a b) a :=
      (((continuous_cost hK.order M).comp' (continuous_id'.sub continuous_const)).mul
        continuous_const).continuousWithinAt
    refine squeeze_zero_norm' (eventually_mem_nhdsWithin.mono
      (fun r hr => hK.norm_duhamel_le hB hr)) ?_
    simpa [cost_zero hK.order] using lim.tendsto
  · exact hK.duhamel_continuousWithinAt
      (IntegrableOn.of_bound measure_Icc_lt_top hmeas B
        ((ae_restrict_mem measurableSet_Icc).mono fun _ hs => hB hs))
      (fun _ => hK.integrable hmeas hB) hB le_rfl h ht.2

/-! ## Applications to solutions -/

theorem KernelOn.integrable_ball (hK : KernelOn a b M p K)
    (hN : NonlinBall a b B L N) (hu : Traj a b u) (hB : Bound a b B u)
    (ht : t ∈ Icc a b) :
    IntervalIntegrable (fun s => K t s (N s (u s))) volume a t :=
  hK.integrable (hN.meas_comp hu.aestronglyMeasurable hB) (hN.bound_comp hB) ht

theorem KernelOn.integrable_nonlin (hK : KernelOn a b M p K)
    (hN : NonlinOn a b N) (hu : Traj a b u)
    {t} (ht : t ∈ Icc a b) :
    IntervalIntegrable (fun s => K t s (N s (u s))) volume a t := by
  obtain ⟨hm, _, hB⟩ := hN.comp hu
  exact hK.integrable hm hB ht

theorem KernelOn.traj_pic_ball (hK : KernelOn a b M p K)
    (hN : NonlinBall a b B L N) (hv : Traj a b v)
    (hu : Traj a b u) (hB : Bound a b B u) :
    Traj a b (pic a K N v u) :=
  hv.add <| Traj.of_continuousOn <|
    hK.duhamel_continuousOn (hN.meas_comp hu.aestronglyMeasurable hB) (hN.bound_comp hB)

theorem Solves.continuousOn_sub (hu : Solves a b K N v u) (hK : KernelOn a b M p K)
    (hN : NonlinOn a b N) : ContinuousOn (u - v) (Icc a b) := by
  obtain ⟨hm, _, hB⟩ := hN.comp hu.toTraj
  refine (hK.duhamel_continuousOn hm hB).congr (fun _ ht => ?_)
  rw [Pi.sub_apply, hu.eqn ht, pic, add_sub_cancel_left]

theorem Solves.continuousOn (hu : Solves a b K N v u)
    (hK : KernelOn a b M p K)
    (hN : NonlinOn a b N) (hv : ContinuousOn v (Icc a b)) :
    ContinuousOn u (Icc a b) := by
  rw [← sub_add_cancel u v]
  exact (hu.continuousOn_sub hK hN).add hv

theorem duhamel_congr {g} (h : EqOn f g (Ioo a b)) :
    EqOn (duhamel a K f) (duhamel a K g) (Icc a b) :=
  fun _ ht => integral_congr_Ioo ht.1 fun _ hs =>
    congrArg _ (h ⟨hs.1, hs.2.trans_le ht.2⟩)

theorem pic_congr (h : EqOn u w (Ioo a b)) :
    EqOn (pic a K N v u) (pic a K N v w) (Icc a b) :=
  fun _ ht => congrArg (_ + ·) (duhamel_congr (fun _ hs => congrArg _ (h hs)) ht)

theorem Solves.congr (hu : Solves a b K N v u) (h : EqOn w u (Icc a b)) :
    Solves a b K N v w :=
  ⟨hu.toTraj.congr h, (h.trans hu.eqn).trans (pic_congr (h.symm.mono Ioo_subset_Icc_self))⟩

theorem Solves.congr_nonlin (hu : Solves a b K N v u)
    {N' : ℝ → X → Y} (h : ∀ s ∈ Ioo a b, N s (u s) = N' s (u s)) :
    Solves a b K N' v u :=
  ⟨hu.toTraj, hu.eqn.trans fun _ ht => congrArg (_ + ·) (duhamel_congr (fun {s} => h s) ht)⟩

end Volterra

end

end

end OAI.Analysis
