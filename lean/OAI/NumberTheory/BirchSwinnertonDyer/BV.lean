module

public import Mathlib.Analysis.Calculus.ContDiff.Deriv
public import Mathlib.MeasureTheory.Integral.IntegrableOn
public import OAI.NumberTheory.BirchSwinnertonDyer.Variation
import Mathlib.MeasureTheory.Integral.IntegralEqImproper

/-!
# Bounded variation API: analysis on ℝ

Includes the L¹ translation estimate needed for Fourier decay.
-/

@[expose] public section

noncomputable section

namespace OAI.NumberTheory.BirchSwinnertonDyer

open _root_.OAI.NumberTheory.BirchSwinnertonDyer

open MeasureTheory Set Filter
open scoped Topology

variable {E F : Type*} {a b C D : ℝ}

section Measurable

variable [PseudoMetricSpace E] {f : ℝ → E} {s : Set ℝ}

namespace BoundedVariationOn
open _root_.BoundedVariationOn

lemma countable_not_continuousWithinAt (hf : BoundedVariationOn f s) :
    {x ∈ s | ¬ContinuousWithinAt f s x}.Countable := by
  obtain ⟨v, hm, _, hi⟩ := hf.variationBound.exists_control
  apply hm.countable_not_continuousAt.mono
  rintro x ⟨hx, hn⟩ hv
  apply hn
  rw [Metric.continuousWithinAt_iff]
  intro ε hε
  obtain ⟨δ, hδ, h⟩ := Metric.continuousAt_iff.mp hv ε hε
  refine ⟨δ, hδ, ?_⟩
  intro y hy d
  apply lt_of_le_of_lt _ (h d)
  rcases le_total x y with hxy | hyx
  · rw [Real.dist_eq]
    exact (hi _ hx _ hy hxy).trans (le_abs_self _)
  · rw [dist_comm, dist_comm (v y), Real.dist_eq]
    exact (hi _ hy _ hx hyx).trans (le_abs_self _)

lemma countable_not_continuousAt (hf : BoundedVariationOn f univ) :
    {x | ¬ContinuousAt f x}.Countable := by
  simpa [continuousWithinAt_univ] using hf.countable_not_continuousWithinAt

lemma ae_continuousAt (hf : BoundedVariationOn f univ) : ∀ᵐ x, ContinuousAt f x :=
  hf.countable_not_continuousAt.measure_zero _

lemma stronglyMeasurable (hf : BoundedVariationOn f univ) : StronglyMeasurable f :=
  StronglyMeasurable.of_countable_not_continuousAt hf.countable_not_continuousAt

lemma measurable [MeasurableSpace E] [BorelSpace E] (hf : BoundedVariationOn f univ) :
    Measurable f :=
  hf.stronglyMeasurable.measurable

end BoundedVariationOn

end Measurable

section Integrable

variable [NormedAddCommGroup E] {f : ℝ → E} {μ : Measure ℝ}

lemma BoundedVariationOn.integrableOn (hf : BoundedVariationOn f univ)
    {s : Set ℝ} (hs : μ s < ⊤) : IntegrableOn f s μ := by
  obtain ⟨B, _, h⟩ := hf.exists_bound
  exact IntegrableOn.of_bound hs hf.stronglyMeasurable.aestronglyMeasurable B
    (.of_forall fun x ↦ h x (mem_univ x))

lemma BoundedVariationOn.integrable [IsFiniteMeasureOnCompacts μ]
    (hf : BoundedVariationOn f univ) (hc : HasCompactSupport f) : Integrable f μ :=
  (hf.integrableOn hc.measure_lt_top).integrable_of_forall_notMem_eq_zero
    (fun _ hx ↦ by_contra fun hn ↦ hx (subset_tsupport _ hn))

lemma VariationBound.norm_le_of_integrable (hf : VariationBound f univ C)
    (hi : Integrable f) (x : ℝ) : ‖f x‖ ≤ C := by
  by_contra! hx
  have hpos := sub_pos.mpr hx
  have h : Integrable (fun _ : ℝ => ‖f x‖ - C) := by
    refine hi.norm.mono' aestronglyMeasurable_const (.of_forall fun y ↦ ?_)
    simp only [Real.norm_eq_abs, abs_of_pos hpos]
    rw [sub_le_iff_le_add]
    apply (norm_le_norm_add_norm_sub (f y) _).trans
    rw [← dist_eq_norm]
    exact add_le_add le_rfl (hf.dist_le (mem_univ _) (mem_univ _))
  have := (integrable_const_iff.mp h).resolve_left hpos.ne'
  simpa using measure_lt_top volume (univ : Set ℝ)

lemma VariationBound.norm_le_of_compact (hf : VariationBound f univ C)
    (hc : HasCompactSupport f) (x : ℝ) : ‖f x‖ ≤ C :=
  hf.norm_le_of_integrable (hf.bv.integrable hc) x

lemma VariationBound.integral [NormedSpace ℝ E] {α X : Type*}
    [LinearOrder α] [MeasurableSpace X] {μ : Measure X}
    {f : α → X → E} {c : X → ℝ} {s : Set α}
    (hv : ∀ᵐ x ∂μ, VariationBound (fun y ↦ f y x) s (c x))
    (hf : ∀ y ∈ s, Integrable (f y) μ) (hc : Integrable c μ) :
    VariationBound (fun y ↦ ∫ x, f y x ∂μ) s (∫ x, c x ∂μ) := by
  apply of_forall_sum_le (integral_nonneg_of_ae (hv.mono fun _ h ↦ h.nonneg))
  intro n u hu hus
  have hd (i) : Integrable (fun x ↦ dist (f (u (i+1)) x) (f (u i) x)) μ := by
    simp only [dist_eq_norm]
    exact ((hf _ (hus _)).sub (hf _ (hus _))).norm
  calc
    _ ≤ ∑ i ∈ Finset.range n, ∫ x, dist (f (u (i+1)) x) (f (u i) x) ∂μ := by
      apply Finset.sum_le_sum
      intro i _
      simp only [dist_eq_norm]
      rw [← integral_sub (hf _ (hus _)) (hf _ (hus _))]
      exact norm_integral_le_integral_norm _
    _ ≤ _ := by
      rw [← integral_finsetSum _ (fun i _ ↦ hd i)]
      exact integral_mono_ae (integrable_finsetSum _ (fun i _ ↦ hd i)) hc
        (hv.mono fun x h ↦ h.sum_dist_le n hu hus)

end Integrable

section Deriv

variable [NormedAddCommGroup E] [NormedSpace ℝ E] [CompleteSpace E]
variable {f f' : ℝ → E} {s : Set ℝ}

lemma VariationBound.of_setIntegral_deriv (hs : s.OrdConnected)
    (hf : ∀ x ∈ s, HasDerivAt f (f' x) x) (hi : IntegrableOn f' s) :
    VariationBound f s (∫ x in s, ‖f' x‖) := by
  have hint : Integrable (fun x ↦ ‖f' x‖) (volume.restrict s) := hi.norm
  apply of_control (fun x ↦ ∫ t in Iic x, ‖f' t‖ ∂volume.restrict s)
  · positivity
  · intro x hx y hy hxy
    have hss : Ioc x y ⊆ s := Ioc_subset_Icc_self.trans (hs.out hx hy)
    rw [← setIntegral_sdiff measurableSet_Iic hint.integrableOn (Iic_subset_Iic.mpr hxy),
      Iic_sdiff_Iic, Measure.restrict_restrict measurableSet_Ioc,
      inter_eq_self_of_subset_left hss, ← intervalIntegral.integral_of_le hxy, dist_eq_norm]
    have hderiv : ∀ t ∈ uIcc x y, HasDerivAt f (f' t) t := by
      rw [uIcc_of_le hxy]
      exact fun t ht ↦ hf t (hs.out hx hy ht)
    rw [← intervalIntegral.integral_eq_sub_of_hasDerivAt hderiv
      ((intervalIntegrable_iff_integrableOn_Ioc_of_le hxy).mpr (hi.mono_set hss))]
    exact intervalIntegral.norm_integral_le_integral_norm hxy
  · intro x _ y _ _
    exact (sub_le_self _ (by positivity)).trans
      (setIntegral_le_integral hint (.of_forall fun _ ↦ norm_nonneg _))

lemma VariationBound.of_integral_deriv (hf : ∀ x, HasDerivAt f (f' x) x)
    (hi : Integrable f') : VariationBound f univ (∫ x, ‖f' x‖) := by
  simpa using of_setIntegral_deriv (s := univ) (by infer_instance)
    (fun x _ ↦ hf x) hi.integrableOn

variable {n : WithTop ℕ∞}

lemma ContDiff.variationBound_Icc (hf : ContDiff ℝ n f) (hn : 1 ≤ n) (a b : ℝ) :
    VariationBound f (Icc a b) (∫ x in Icc a b, ‖deriv f x‖) :=
  .of_setIntegral_deriv (by infer_instance)
    (fun x _ ↦ (hf.differentiable (lt_of_lt_of_le zero_lt_one hn).ne' x).hasDerivAt)
    (hf.continuous_deriv hn).integrableOn_Icc

lemma ContDiff.boundedVariationOn_Icc (hf : ContDiff ℝ n f) (hn : 1 ≤ n) (a b : ℝ) :
    BoundedVariationOn f (Icc a b) :=
  (hf.variationBound_Icc hn a b).bv

end Deriv

section Compact

variable {n : WithTop ℕ∞}

lemma BoundedVariationOn.of_compact [NormedAddCommGroup E] {f : ℝ → E}
    (hc : HasCompactSupport f) (h : ∀ a b, BoundedVariationOn f (Icc a b)) :
    BoundedVariationOn f univ := by
  obtain ⟨a, ha⟩ := hc.bddBelow
  obtain ⟨b, hb⟩ := hc.bddAbove
  have hs : Function.support f ⊆ Icc a b :=
    (subset_tsupport f).trans fun _ hx ↦ ⟨ha hx, hb hx⟩
  rw [← indicator_eq_self.mpr hs]
  exact (h a b).indicator (by infer_instance)

lemma ContDiff.boundedVariationOn [NormedAddCommGroup E] [NormedSpace ℝ E] [CompleteSpace E]
    {f : ℝ → E} (hf : ContDiff ℝ n f) (hn : 1 ≤ n) (hc : HasCompactSupport f) :
    BoundedVariationOn f univ :=
  .of_compact hc (hf.boundedVariationOn_Icc hn)

lemma BoundedVariationOn.contDiff_mul [NormedRing E] [NormedSpace ℝ E] [CompleteSpace E]
    {f g : ℝ → E} (hf : BoundedVariationOn f univ) (hc : HasCompactSupport f)
    (hg : ContDiff ℝ n g) (hn : 1 ≤ n) :
    BoundedVariationOn (fun x ↦ g x * f x) univ :=
  .of_compact (hc.mul_left (f := g)) fun a b ↦
    (hg.boundedVariationOn_Icc hn a b).mul (hf.mono (subset_univ _))

end Compact

lemma LipschitzOnWith.variationBound [PseudoMetricSpace E] {K : NNReal} {f : ℝ → E}
    (hf : LipschitzOnWith K f (Icc a b)) (hab : a ≤ b) :
    VariationBound f (Icc a b) (K * (b-a)) := by
  have hid : VariationBound id (Icc a b) (b-a) :=
    monotoneOn_id.variationBound hab (fun _ h ↦ h.1) (fun _ h ↦ h.2)
  exact hid.of_dist_le_mul K.coe_nonneg hf.dist_le_mul

/-! ## L¹ translation estimate -/

namespace VariationBound
variable [PseudoMetricSpace E] {f : ℝ → E}

/-- The L¹ translation estimate (applied only when integrability is already known). -/
lemma integral_dist_add_add_le (hf : VariationBound f univ C) (u v : ℝ) :
    ∫ x, dist (f (x + u)) (f (x + v)) ≤ |u - v| * C := by
  wlog huv : v ≤ u generalizing u v
  · simpa only [dist_comm (f (_ + u)), abs_sub_comm u v] using this v u (le_of_not_ge huv)
  rw [abs_of_nonneg (sub_nonneg.mpr huv)]
  by_cases hi : Integrable (fun x ↦ dist (f (x + u)) (f (x + v)))
  swap
  · rw [integral_undef hi]
    exact mul_nonneg (sub_nonneg.mpr huv) hf.nonneg
  obtain ⟨w, hm, hw, hd⟩ := hf.exists_control
  have hwt (d : ℝ) : Monotone fun x ↦ w (x + d) :=
    fun _ _ h ↦ hm (by gcongr)
  apply le_of_tendsto (intervalIntegral_tendsto_integral hi tendsto_neg_atTop_atBot tendsto_id)
  filter_upwards [eventually_ge_atTop (0 : ℝ)] with b hb
  calc
    _ ≤ ∫ x in -b..b, (w (x + u) - w (x + v)) := by
      refine intervalIntegral.integral_mono_on (show -b ≤ b by linarith) hi.intervalIntegrable
        ((hwt u).intervalIntegrable.sub (hwt v).intervalIntegrable) ?_
      exact fun x _ ↦ hd _ (mem_univ _) _ (mem_univ _) (by gcongr)
    _ = (∫ x in (b+v)..(b+u), w x) - ∫ x in (-b+v)..(-b+u), w x := by
      rw [intervalIntegral.integral_sub (hwt u).intervalIntegrable (hwt v).intervalIntegrable,
        intervalIntegral.integral_comp_add_right, intervalIntegral.integral_comp_add_right,
        intervalIntegral.integral_interval_sub_interval_comm hm.intervalIntegrable
          hm.intervalIntegrable hm.intervalIntegrable,
        intervalIntegral.integral_symm (-b + u), intervalIntegral.integral_symm (b + u)]
      ring
    _ ≤ ∫ x in (b+v)..(b+u), C := by
      apply le_trans (sub_le_self _ (intervalIntegral.integral_nonneg
        (by gcongr) (fun x _ ↦ (hw x).1)))
      exact intervalIntegral.integral_mono_on (by gcongr) hm.intervalIntegrable
        intervalIntegrable_const (fun x _ ↦ (hw x).2)
    _ = (u - v) * C := by simp

lemma integral_dist_add_le (hf : VariationBound f univ C) (u : ℝ) :
    ∫ x, dist (f (x + u)) (f x) ≤ |u| * C := by
  simpa using hf.integral_dist_add_add_le u 0

end VariationBound

end OAI.NumberTheory.BirchSwinnertonDyer
