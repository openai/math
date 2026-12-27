module
public import Mathlib.Analysis.SpecialFunctions.Integrals.Basic

/-! Integration of gap functions in profile distance. -/

@[expose] public noncomputable section

namespace OAI.NumberTheory.BirchSwinnertonDyer

open MeasureTheory Filter Topology
open Set

namespace BSD.H.Model

/-- Bounded descent on the positive ray. -/
def Declines (m : ℝ) (f : ℝ → ℝ) :=
  ∀ ⦃s t : ℝ⦄, 0 ≤ s → s ≤ t → f t ≤ f s ∧ f s ≤ f t + m*(t-s)

namespace Declines
variable {m : ℝ} {f : ℝ → ℝ}

lemma mono (h : Declines m f) {k} (hk : m ≤ k) : Declines k f :=
  fun _ _ hs hst => ⟨(h hs hst).1, (h hs hst).2.trans
    (add_le_add le_rfl (mul_le_mul_of_nonneg_right hk (sub_nonneg.mpr hst)))⟩

lemma dist_le (h : Declines m f) {s t} (hs : 0 ≤ s) (ht : 0 ≤ t) :
    dist (f s) (f t) ≤ m * dist s t := by
  wlog g : s ≤ t generalizing s t
  · rw [dist_comm,dist_comm s]; exact this ht hs (le_of_not_ge g)
  rw [Real.dist_eq, Real.dist_eq, abs_of_nonneg (sub_nonneg.mpr (h hs g).1),
    abs_of_nonpos (sub_nonpos.mpr g),neg_sub]
  exact sub_le_iff_le_add'.mpr (h hs g).2

lemma continuousOn (h : Declines m f) : ContinuousOn f (Ici 0) :=
  (LipschitzOnWith.of_dist_le_mul (K := m.toNNReal)
    (fun _ hs _ ht => (h.mono (Real.le_coe_toNNReal _)).dist_le hs ht)).continuousOn

section Limit
variable {I : Type*} {l : Filter I} [l.NeBot]
  {v : I → ℝ} {F : I → ℝ → ℝ}

lemma lim (hv : Tendsto v l (𝓝 m)) (d : ∀ᶠ i in l, Declines (v i) (F i))
    (h : ∀ t, 0 ≤ t → Tendsto (fun i => F i t) l (𝓝 (f t))) : Declines m f := by
  intro s t hs g
  exact ⟨le_of_tendsto_of_tendsto (h t (hs.trans g)) (h s hs) (d.mono fun _ a => (a hs g).1),
    le_of_tendsto_of_tendsto (h s hs) ((h t (hs.trans g)).add (hv.mul_const _))
      (d.mono fun _ a => (a hs g).2)⟩

lemma local_lim (hv : Tendsto v l (𝓝 m)) (d : ∀ᶠ i in l, Declines (v i) (F i))
    (h : ∀ t, 0 ≤ t → Tendsto (fun i => F i t) l (𝓝 (f t))) :
    TendstoLocallyUniformlyOn F f l (Ici 0) := by
  rw [Metric.tendstoLocallyUniformlyOn_iff]
  intro ε hε x hx
  obtain ⟨k,hk⟩ := exists_gt m
  have e : ∀ᶠ y in 𝓝[Ici 0] x, k * dist x y < ε/3 :=
    (continuous_const.mul (continuous_const.dist continuous_id')).continuousWithinAt.eventually
      (gt_mem_nhds (by simpa using hε))
  refine ⟨_,e.and self_mem_nhdsWithin, ?_⟩
  filter_upwards [d,hv.eventually (gt_mem_nhds hk),
    Metric.tendsto_nhds.mp (h x hx) (ε/3) (by positivity)] with i hi hk' he y
  rintro ⟨g,hy⟩
  rw [dist_comm]
  apply lt_of_le_of_lt (dist_triangle4 _ (F i x) (f x) _)
  rw [dist_comm (F i y)]
  have := ((hi.mono hk'.le).dist_le hx hy).trans_lt g
  have := (((lim hv d h).mono hk.le).dist_le hx hy).trans_lt g
  linarith

end Limit

lemma int_box (h : Declines m f) (r : ℝ) : IntegrableOn f (Icc 0 r) :=
  (h.continuousOn.mono Icc_subset_Ici_self).integrableOn_Icc

lemma integrable (h : Declines m f) {r} (hr : 0 ≤ r) (hz : ∀ t, r ≤ t → f t = 0) :
    IntegrableOn f (Ici 0) := by
  rw [← Icc_union_Ioi_eq_Ici hr,integrableOn_union]
  refine ⟨h.int_box _, Integrable.congr integrableOn_zero ?_⟩
  filter_upwards [ae_restrict_mem measurableSet_Ioi] with t ht
  exact (hz t (le_of_lt ht)).symm

lemma reduce {r} (hz : ∀ t, r ≤ t → f t = 0) :
    ∫ t in Ici 0, f t = ∫ t in Icc 0 r, f t := by
  apply setIntegral_eq_of_subset_of_forall_sdiff_eq_zero measurableSet_Ici Icc_subset_Ici_self
  rintro t ⟨ht,g⟩
  exact hz t (le_of_not_ge fun a => g ⟨ht,a⟩)

lemma integral_lim {I : Type*} {l : Filter I} [l.NeBot]
    {v : I → ℝ} {F : I → ℝ → ℝ}
    (hv : Tendsto v l (𝓝 m)) (d : ∀ᶠ i in l, Declines (v i) (F i))
    (h : ∀ t, 0 ≤ t → Tendsto (fun i => F i t) l (𝓝 (f t)))
    {r : ℝ} (hr : 0 ≤ r) (hz : ∀ᶠ i in l, ∀ t, r ≤ t → F i t = 0) :
    Tendsto (fun i => ∫ t in Ici 0, F i t) l (𝓝 (∫ t in Ici 0, f t)) := by
  have hz' (t) (g : r ≤ t) : f t = 0 :=
    tendsto_nhds_unique_of_eventuallyEq (h t (hr.trans g)) tendsto_const_nhds (hz.mono fun _ a => a t g)
  have u : TendstoUniformlyOn F f l (Icc 0 r) :=
    (tendstoLocallyUniformlyOn_iff_tendstoUniformlyOn_of_compact isCompact_Icc).mp
      ((local_lim hv d h).mono Icc_subset_Ici_self)
  rw [Metric.tendstoUniformlyOn_iff] at u
  rw [Metric.tendsto_nhds]
  intro ε hε
  let δ := ε / (r+1)
  have hδ : 0 < δ := by unfold δ; positivity
  filter_upwards [u δ hδ,hz,d] with i hu hz hi
  rw [dist_comm, dist_eq_norm, reduce hz', reduce hz, ← integral_sub ((lim hv d h).int_box _) (hi.int_box _)]
  refine lt_of_le_of_lt (norm_setIntegral_le_of_norm_le_const (C := δ)
    isCompact_Icc.measure_lt_top (fun t ht => by rw [← dist_eq_norm]; exact (hu t ht).le)) ?_
  rw [Real.volume_real_Icc_of_le hr,sub_zero]
  have : δ*(r+1) = ε := div_mul_cancel₀ _ (by positivity)
  linarith

end Declines

def area (A B : ℝ → ℝ) : ℝ :=
  2 * ((∫ t in Ici 0, A t) + ∫ t in Ici 0, B t)

private lemma area_tail {B D : ℝ → ℝ} (hB : IntegrableOn B (Ici 0)) {s} (hs : 0 ≤ s)
    (h : ∀ t, 0 ≤ t → B (s+t) = D t) :
    ∫ t in Ici 0, B t = (∫ t in 0..s, B t) + ∫ t in Ici 0, D t := by
  have H := ((measurePreserving_add_left volume s).restrict_preimage
    (measurableSet_Ioi (a := s))).integral_comp
    (Homeomorph.addLeft s).measurableEmbedding B
  have e : (s+·) ⁻¹' Ioi s = Ioi 0 := by ext; simp
  rw [e] at H
  rw [integral_Ici_eq_integral_Ioi,integral_Ici_eq_integral_Ioi,
    ← intervalIntegral.integral_interval_add_Ioi (b := s)
      (hB.mono_set Ioi_subset_Ici_self)
      (hB.mono_set (fun _ ht => hs.trans (le_of_lt ht))), ← H]
  exact congrArg (_ + ·) (setIntegral_congr_fun measurableSet_Ioi fun t ht => h t (le_of_lt ht))

lemma area_shift {A B C D : ℝ → ℝ} (hB : IntegrableOn B (Ici 0))
    (hC : IntegrableOn C (Ici 0)) {s v m} (hs : 0 ≤ s)
    (h₁ : ∀ t, 0 ≤ t → C (s+t) = A t)
    (h₂ : ∀ t, 0 ≤ t → B (s+t) = D t)
    (h₃ : ∀ t, 0 ≤ t → t ≤ s → C (s-t) = B t + (v+m*t)) :
    area C D = area A B + 2*s*v + m*s^2 := by
  have i : IntervalIntegrable B volume 0 s :=
    (intervalIntegrable_iff_integrableOn_Ioc_of_le hs).mpr
      (hB.mono_set (fun _ h => h.1.le))
  have e : ∫ t in 0..s, C (s-t) = ∫ t in 0..s, B t + (v+m*t) :=
    intervalIntegral.integral_congr fun t ht => h₃ t
      ((uIcc_of_le hs ▸ ht : t ∈ Icc 0 s)).1 ((uIcc_of_le hs ▸ ht : t ∈ Icc 0 s)).2
  rw [intervalIntegral.integral_comp_sub_left, sub_self,sub_zero,
    intervalIntegral.integral_add i (Continuous.intervalIntegrable (by fun_prop) _ _),
    intervalIntegral.integral_add intervalIntegrable_const
      (Continuous.intervalIntegrable (by fun_prop) _ _),
    intervalIntegral.integral_const,intervalIntegral.integral_const_mul,integral_id] at e
  rw [area,area, area_tail hB hs h₂, area_tail hC hs h₁, e, smul_eq_mul]
  ring

lemma area_rigid {A B C D : ℝ → ℝ} (hA : IntegrableOn A (Ici 0)) (hB : IntegrableOn B (Ici 0))
    (hC : IntegrableOn C (Ici 0)) (hD : IntegrableOn D (Ici 0))
    (ac : ContinuousOn A (Ici 0)) (cc : ContinuousOn C (Ici 0))
    (hle : ∀ t, 0 ≤ t → A t ≤ C t)
    (hle' : ∀ t, 0 ≤ t → B t ≤ D t)
    (h : area C D ≤ area A B) :
    EqOn A C (Ici 0) := by
  have ae : A ≤ᵐ[volume.restrict (Ici 0)] C :=
    (ae_restrict_mem measurableSet_Ici).mono hle
  have ae' : B ≤ᵐ[volume.restrict (Ici 0)] D :=
    (ae_restrict_mem measurableSet_Ici).mono hle'
  refine Measure.eqOn_of_ae_eq ((integral_eq_iff_of_ae_le hA hC ae).mp ?_) ac cc (by simp)
  apply (integral_mono_ae hA hC ae).antisymm
  unfold area at h
  linarith [integral_mono_ae hB hD ae']

end BSD.H.Model

end OAI.NumberTheory.BirchSwinnertonDyer
