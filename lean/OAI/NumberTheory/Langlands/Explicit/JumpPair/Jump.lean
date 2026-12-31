module

public import OAI.NumberTheory.Langlands.Explicit.SimpleMer
public import Mathlib.MeasureTheory.Integral.Bochner.Basic
public import Mathlib.MeasureTheory.Measure.Lebesgue.Basic
public import Mathlib.Analysis.SpecialFunctions.Trigonometric.Basic

import Mathlib.Analysis.SpecialFunctions.ImproperIntegrals
import Mathlib.MeasureTheory.Integral.DominatedConvergence
import Mathlib.Topology.UniformSpace.LocallyUniformConvergence
import Mathlib.MeasureTheory.Group.Integral
import Mathlib.MeasureTheory.Measure.Haar.NormedSpace

/-!
# Boundary jump of a simple-pole meromorphic function
-/

@[expose] public section
noncomputable section

open Complex Filter Set MeasureTheory
open scoped Real Topology

namespace OAI.NumberTheory.Langlands.Explicit

/-- Analytic elements on the open right and left half-planes of one simple-pole
meromorphic function. -/
def JumpPair (R L r : ℂ → ℂ) : Prop :=
  ∃ f, SimpleMer f r ∧ ElementOn f R {z | 0 < z.re} ∧ ElementOn f L {z | z.re < 0}

namespace JumpPair

variable {R L r : ℂ → ℂ} (h : JumpPair R L r)
include h

lemma sub {R' L' s} (h' : JumpPair R' L' s) :
    JumpPair (fun z ↦ R z - R' z) (fun z ↦ L z - L' z) (fun z ↦ r z - s z) := by
  obtain ⟨f,hf,hr,hl⟩ := h
  obtain ⟨g,hg,hr',hl'⟩ := h'
  exact ⟨_, hf.sub hg, hr.sub hr', hl.sub hl'⟩

omit h in
lemma pole (u : ℝ) (c : ℂ) :
    JumpPair (fun z ↦ c/(z-I*u)) (fun z ↦ c/(z-I*u)) (fun z ↦ if I*u = z then c else 0) := by
  refine ⟨_, SimpleMer.pole _ _, .self ?_, .self ?_⟩
  all_goals
    intro z hz
    refine analyticAt_const.div (analyticAt_id.sub analyticAt_const) (sub_ne_zero.mpr ?_)
    rintro rfl
    simp at hz

lemma residue_eq_zero {z : ℂ} (hz : z.re ≠ 0) : r z = 0 := by
  obtain ⟨f,hf,hr,hl⟩ := h
  rcases hz.lt_or_gt with h | h
  · exact hl.residue_eq_zero (hf z) h
  · exact hr.residue_eq_zero (hf z) h

lemma tendsto_residue (t : ℝ) :
    Tendsto (fun σ : ℝ ↦ (σ : ℂ) * R (σ+I*t)) (𝓝[>] 0) (𝓝 (r (I*t))) := by
  obtain ⟨f,hf,hr,_⟩ := h
  have ht : Tendsto (fun σ : ℝ ↦ σ+I*t) (𝓝[>] 0) (𝓝[{z | 0 < z.re}] (I*t)) :=
    tendsto_nhdsWithin_iff.mpr ⟨by
      simpa using (((continuous_ofReal.tendsto 0).mono_left nhdsWithin_le_nhds).add_const (I*t)),
      eventually_mem_nhdsWithin.mono (fun _ h ↦ by simpa using h)⟩
  have he : I * (t : ℂ) ∉ {z : ℂ | 0 < z.re} := by simp
  refine ((hf _).tendsto.comp (ht.mono_right (nhdsWithin_mono _
    (subset_compl_singleton_iff.mpr he)))).congr' ?_
  filter_upwards [ht.eventually (hr.boundary (hf.meromorphic _) he)] with σ e
  simp [Function.comp, e]

lemma continuous_jump {σ : ℝ} (hσ : 0 < σ) :
    Continuous (fun t : ℝ ↦ R (σ+I*t) - L (-σ+I*t)) := by
  obtain ⟨_,_,hr,hl⟩ := h
  rw [continuous_iff_continuousAt]
  exact fun t ↦ ((hr.analytic _ (by simpa)).continuousAt.comp (by fun_prop)).sub
    ((hl.analytic _ (by simpa)).continuousAt.comp (by fun_prop))

lemma local_zero {t : ℝ} (he : r (I*t) = 0) :
    Tendsto (fun v : ℝ × ℝ ↦ R (v.1 + I*v.2) - L (-v.1 + I*v.2))
      (𝓝[>] 0 ×ˢ 𝓝 t) (𝓝 0) := by
  obtain ⟨f,hf,hr,hl⟩ := h
  have hz := hf (I*t)
  rw [he] at hz
  obtain ⟨a,ha⟩ := hz.removable
  have lim {g U} (hg : ElementOn f g U) (hz : I * t ∉ U) :
      Tendsto g (𝓝[U] (I*t)) (𝓝 a) :=
    (ha.mono_left (nhdsWithin_mono _ (subset_compl_singleton_iff.mpr hz))).congr'
      (hg.boundary (hf.meromorphic _) hz)
  rw [← sub_self a]
  have h1 : Tendsto (fun v : ℝ × ℝ ↦ (v.1 : ℂ)) (𝓝[>] 0 ×ˢ 𝓝 t) (𝓝 0) := by
    rw [← ofReal_zero]
    exact (tendsto_fst.mono_right nhdsWithin_le_nhds).ofReal
  have h2 : Tendsto (fun v : ℝ × ℝ ↦ I*v.2) (𝓝[>] 0 ×ˢ 𝓝 t) (𝓝 (I*t)) :=
    tendsto_snd.ofReal.const_mul _
  have hp : ∀ᶠ v : ℝ × ℝ in 𝓝[>] 0 ×ˢ 𝓝 t, 0 < v.1 :=
    tendsto_fst.eventually eventually_mem_nhdsWithin
  apply Tendsto.sub
  · exact (lim hr (by simp)).comp (f := fun v : ℝ × ℝ ↦ v.1 + I*v.2)
      (tendsto_nhdsWithin_iff.mpr ⟨by simpa using h1.add h2, by simpa⟩)
  · exact (lim hl (by simp)).comp (f := fun v : ℝ × ℝ ↦ -v.1 + I*v.2)
      (tendsto_nhdsWithin_iff.mpr ⟨by simpa using h1.neg.add h2, by simpa⟩)

lemma uniform_zero {K : Set ℝ} (hK : IsCompact K) (he : ∀ t ∈ K, r (I*t) = 0) :
    TendstoUniformlyOn (fun σ t : ℝ ↦ R (σ+I*t) - L (-σ+I*t)) (fun _ ↦ 0) (𝓝[>] 0) K := by
  rw [← tendstoLocallyUniformlyOn_iff_tendstoUniformlyOn_of_compact hK,
    tendstoLocallyUniformlyOn_iff_forall_tendsto]
  intro t ht
  rw [uniformity_eq_comap_nhds_zero, tendsto_comap_iff]
  simp only [Function.comp_def, sub_zero]
  exact (h.local_zero (he t ht)).mono_left (Filter.prod_mono le_rfl nhdsWithin_le_nhds)

variable {φ : ℝ → ℂ} (hd : Continuous φ) (hc : HasCompactSupport φ)
include hd hc

lemma tendsto_integral_zero (he : ∀ t ∈ tsupport φ, r (I*t) = 0) :
    Tendsto (fun σ : ℝ ↦ ∫ t, φ t * (R (σ+I*t) - L (-σ+I*t))) (𝓝[>] 0) (𝓝 0) := by
  have ht := h.uniform_zero hc he
  rw [← integral_zero (α := ℝ) (μ := volume) ℂ]
  apply tendsto_integral_filter_of_dominated_convergence (fun t ↦ ‖φ t‖)
  · filter_upwards [self_mem_nhdsWithin] with σ hσ
    exact (hd.mul (h.continuous_jump hσ)).aestronglyMeasurable
  · filter_upwards [Metric.tendstoUniformlyOn_iff.mp ht 1 one_pos] with σ hσ
    refine ae_of_all _ fun t ↦ ?_
    rw [norm_mul]
    by_cases hs : t ∈ tsupport φ
    · exact mul_le_of_le_one_right (norm_nonneg _) (by simpa only [dist_zero_left] using (hσ t hs).le)
    · simp [image_eq_zero_of_notMem_tsupport hs]
  · exact (hd.integrable_of_hasCompactSupport hc).norm
  · refine ae_of_all _ fun t ↦ ?_
    by_cases hs : t ∈ tsupport φ
    · simpa using (ht.tendsto_at hs).const_mul (φ t)
    · simp [image_eq_zero_of_notMem_tsupport hs]

omit h hd hc in
private lemma jump_scaled (σ t u : ℝ) (hσ : 0 < σ) (c : ℂ) :
    (σ : ℂ) * (c / (σ + I*(u + σ*t) - I*u) - c / (-σ + I*(u + σ*t) - I*u)) =
      ((1 + t^2 : ℝ)⁻¹ : ℝ) • (2*c) := by
  have e : (σ : ℂ) + I*(u+σ*t) - I*u = σ*(1+I*t) := by ring
  have d : -(σ : ℂ) + I*(u+σ*t) - I*u = σ*(-1+I*t) := by ring
  have eq : (1 + I*t) * (-1 + I*t) = -(1 + (t : ℂ)^2) := by
    linear_combination (t : ℂ)^2 * I_sq
  have ne : -(1 + (t : ℂ)^2) ≠ 0 := by
    rw [neg_ne_zero]
    exact_mod_cast (by positivity : (1 + t^2) ≠ 0)
  rw [← eq] at ne
  obtain ⟨n₁,n₂⟩ := mul_ne_zero_iff.mp ne
  rw [e, d]
  rw [real_smul, ofReal_inv, ofReal_add, ofReal_pow, ofReal_one]
  rw [← neg_eq_iff_eq_neg.mpr eq]
  have ns := ofReal_ne_zero.mpr hσ.ne'
  field_simp
  ring

omit h hd hc in
private lemma scale_integral (f : ℝ → ℂ) (u : ℝ) {σ : ℝ} (hσ : 0 < σ) :
    ∫ t, f t = ∫ t, (σ : ℂ) * f (u+σ*t) := by
  rw [integral_const_mul, Measure.integral_comp_mul_left (fun t ↦ f (u+t)),
    integral_add_left_eq_self, abs_inv, abs_of_pos hσ, real_smul, ofReal_inv,
    mul_inv_cancel_left₀ (ofReal_ne_zero.mpr hσ.ne')]

omit h in
private lemma tendsto_integral_pole (u : ℝ) (c : ℂ) :
    Tendsto (fun σ : ℝ ↦ ∫ t, φ t *
      (c/(σ+I*t-I*u) - c/(-σ+I*t-I*u))) (𝓝[>] 0) (𝓝 (2 * π * (φ u * c))) := by
  let G (σ t : ℝ) := (1 + t^2)⁻¹ • (φ (u+σ*t) * (2*c))
  obtain ⟨C,hC⟩ := hc.exists_bound_of_continuous hd
  have ht : Tendsto (fun σ ↦ ∫ t, G σ t) (𝓝[>] 0) (𝓝 (∫ t, G 0 t)) := by
    apply tendsto_integral_filter_of_dominated_convergence
      (fun t ↦ (1+t^2)⁻¹ * (C * ‖2*c‖))
    · refine Eventually.of_forall fun σ ↦ Continuous.aestronglyMeasurable ?_
      unfold G
      fun_prop (disch := intro x; positivity)
    · exact Eventually.of_forall fun σ ↦ ae_of_all _ (fun t ↦ by
        unfold G; rw [norm_smul, Real.norm_of_nonneg (by positivity), norm_mul]
        gcongr; apply hC)
    · exact integrable_inv_one_add_sq.mul_const _
    · exact ae_of_all _ fun t ↦ (show Continuous (fun σ ↦ G σ t) by unfold G; fun_prop)
        |>.continuousAt |>.continuousWithinAt |>.tendsto
  have e : ∫ t, G 0 t = 2 * π * (φ u * c) := by
    simp only [G, zero_mul, add_zero, integral_smul_const, integral_univ_inv_one_add_sq]
    rw [real_smul]
    ring
  rw [e] at ht
  refine ht.congr' ?_
  filter_upwards [self_mem_nhdsWithin] with σ hσ
  symm
  rw [scale_integral _ u hσ]
  refine integral_congr_ae (ae_of_all _ (fun t ↦ ?_))
  dsimp only [G]
  rw [mul_left_comm, ofReal_add, ofReal_mul, jump_scaled σ t u hσ, mul_smul_comm]

lemma integrable {σ : ℝ} (hσ : 0 < σ) :
    Integrable (fun t ↦ φ t * (R (σ+I*t) - L (-σ+I*t))) :=
  (hd.mul (h.continuous_jump hσ)).integrable_of_hasCompactSupport hc.mul_right

lemma tendsto_integral_finset (s : Finset ℝ) (he : ∀ t ∈ tsupport φ, t ∉ s → r (I*t) = 0) :
    Tendsto (fun σ : ℝ ↦ ∫ t, φ t * (R (σ+I*t) - L (-σ+I*t))) (𝓝[>] 0)
      (𝓝 (2 * π * ∑ t ∈ s, φ t * r (I*t))) := by
  induction s using Finset.induction_on generalizing R L r with
  | empty => simpa using h.tendsto_integral_zero hd hc (fun t ht ↦ he _ ht (by simp))
  | @insert u s hu ih =>
    let c := r (I*u)
    have hp := pole u c
    have hk : ∀ t ∈ tsupport φ, t ∉ s →
        r (I*t) - (if I*u = I*t then c else 0) = 0 := by
      intro t ht ht'
      split
      next e => rw [← e]; exact sub_self _
      next e =>
        have hne : t ≠ u := fun h ↦ e (by rw [h])
        rw [sub_zero]
        exact he t ht (by simp [hne, ht'])
    have et : (∑ t ∈ s, φ t * r (I*t)) =
        ∑ t ∈ s, φ t * (r (I*t) - (if I*u = I*t then c else 0)) := by
      apply Finset.sum_congr rfl
      intro t ht
      rw [ite_eq_right, sub_zero]
      intro e
      exact (ne_of_mem_of_not_mem ht hu) (ofReal_injective (mul_left_cancel₀ I_ne_zero e.symm))
    rw [Finset.sum_insert hu, et, mul_add]
    refine ((tendsto_integral_pole hd hc u c).add (ih (h.sub hp) hk)).congr' ?_
    filter_upwards [self_mem_nhdsWithin] with σ hσ
    rw [← integral_add (hp.integrable hd hc hσ) ((h.sub hp).integrable hd hc hσ)]
    refine integral_congr_ae (ae_of_all _ (fun t ↦ ?_))
    dsimp; ring

omit hd hc in
lemma finite_inter {K : Set ℝ} (hk : IsCompact K) : {t ∈ K | r (I*t) ≠ 0}.Finite := by
  obtain ⟨f,hf,_,_⟩ := h
  let g (t : ℝ) := I*t
  have hc : Continuous g := by unfold g; fun_prop
  have hi : Function.Injective g :=
    fun _ _ e ↦ ofReal_injective (mul_left_cancel₀ I_ne_zero e)
  exact ((hf.finite_inter (hk.image hc)).preimage hi.injOn).subset
    fun t ht ↦ ⟨⟨_, ht.1, rfl⟩, ht.2⟩

end JumpPair
end OAI.NumberTheory.Langlands.Explicit
