module

public import OAI.NumberTheory.Langlands.ArithmeticIntersections.SpectraDefs
public import OAI.Analysis.Langlands.Frobenius
import OAI.NumberTheory.Langlands.ArithmeticIntersections.SpectraSample
import OAI.NumberTheory.Langlands.Matrix.Frobenius
import OAI.NumberTheory.Langlands.CompactFourierBasic

/-!
# Controlled signals and energy truncation

We work on the signal rather than profile side:
`F z = √(scale z) * P z`. Isolate the Fourier tail condition
needed for unweighted truncation: uniform reciprocal decay on
all bounded open intervals, supported on finitely many angular modes.
-/

@[expose] public section
noncomputable section

namespace OAI.NumberTheory.Langlands.FundamentalCurve

open ArithmeticIntersections _root_.MeasureTheory TimeGroup
open scoped Analysis.Langlands.Frobenius _root_.Matrix ComplexConjugate

variable {G : Type*}

/-- Truncate to an open interval around `a`. -/
def clip (a b : ℝ) (F : TimeGroup G → ℂ) (z : TimeGroup G) : ℂ :=
  if |z.1.toAdd - a| < b then F z else 0

variable [Group G] [TopologicalSpace G] [IsTopologicalGroup G] [CompactSpace G]
  [MeasurableSpace G] [BorelSpace G]
  {F H : TimeGroup G → ℂ}

/-- Integrable, with clipped samples controlled uniformly. -/
structure ClipBounds (F : TimeGroup G → ℂ) : Prop where
  int : Integrable F (kappa G)
  tail : ∃ s : Finset (UDual G), ∀ ρ ∉ s, ∀ a b t, sample (clip a b F) ρ t = 0
  decay (ρ : UDual G) : ∃ C, ∀ a b t, ‖sample (clip a b F) ρ t‖ * (1 + |t|) ≤ C

lemma integrable_clip (h : Integrable F (kappa G)) (a b : ℝ) :
    Integrable (clip a b F) (kappa G) := by
  classical
  rw [show clip a b F = ({z : TimeGroup G | |z.1.toAdd - a| < b}).indicator F by
    funext z; simp [clip, Set.indicator]]
  apply h.indicator
  exact measurableSet_lt (by fun_prop) measurable_const

namespace ClipBounds

lemma transfer (h : ClipBounds F) (hi : Integrable H (kappa G))
    (d : UDual G ≃ UDual G) (C : ℝ) (hc : 0 ≤ C)
    (step : ∀ a b ρ t, ∃ a' b' t', |t'| = |t| ∧
      ‖sample (clip a b H) ρ t‖ ≤ C * ‖sample (clip a' b' F) (d ρ) t'‖) :
    ClipBounds H where
  int := hi
  tail := by
    classical
    obtain ⟨s, hs⟩ := h.tail
    refine ⟨s.image d.symm, fun ρ hρ a b t => ?_⟩
    obtain ⟨a', b', t', _, ht⟩ := step a b ρ t
    rw [hs _ (fun hh => hρ <| Finset.mem_image.mpr ⟨d ρ, hh, d.symm_apply_apply ρ⟩),
      norm_zero, mul_zero] at ht
    exact norm_le_zero_iff.mp ht
  decay ρ := by
    obtain ⟨K, hk⟩ := h.decay (d ρ)
    refine ⟨C * K, fun a b t => ?_⟩
    obtain ⟨a', b', t', he, ht⟩ := step a b ρ t
    apply le_trans (mul_le_mul_of_nonneg_right ht (by positivity))
    rw [mul_assoc, ← he]
    exact mul_le_mul_of_nonneg_left (hk ..) hc

lemma smul (h : ClipBounds F) (c : ℂ) : ClipBounds (c • F) := by
  apply h.transfer (H := c • F) (h.int.const_mul _) (Equiv.refl _) _ (norm_nonneg c)
  intro a b ρ t
  refine ⟨a, b, t, rfl, ?_⟩
  rw [show clip a b (c • F) = c • clip a b F by ext; simp [clip, mul_ite],
    sample_smul, norm_smul, Equiv.refl_apply]

lemma conj_inv (h : ClipBounds F) : ClipBounds (fun z => conj (F z⁻¹)) := by
  apply h.transfer (H := fun z => conj (F z⁻¹))
    (Complex.conjCLE.toContinuousLinearMap.integrable_comp h.int.comp_inv)
    (Equiv.refl _) _ zero_le_one
  intro a b ρ t
  refine ⟨-a, b, t, rfl, ?_⟩
  have he : clip a b (fun z => conj (F z⁻¹)) = (fun z => conj (clip (-a) b F z⁻¹)) := by
    funext z
    simp [clip, apply_ite (conj : ℂ → ℂ)]
    rw [neg_add_eq_sub, abs_sub_comm]
  rw [he, sample_conj_inv (integrable_clip h.int ..), one_mul]
  exact (norm_star _).le

lemma mul_right (h : ClipBounds F) (y : TimeGroup G) :
    ClipBounds (fun z => F (z * y)) := by
  apply h.transfer (h.int.comp_mul_right y) (Equiv.refl _) _ zero_le_one
  intro a b ρ t
  refine ⟨a + y.1.toAdd, b, t, rfl, ?_⟩
  have he : clip a b (fun z => F (z * y)) = fun z => clip (a + y.1.toAdd) b F (z * y) := by
    funext z
    simp [clip]
  rw [he, sample_mul_right (integrable_clip h.int ..), one_mul]
  exact (Matrix.frobenius_norm_unitary_mul ((TimeMode.urep (ρ, t)).unitary y) _).le

lemma zero : ClipBounds (0 : TimeGroup G → ℂ) := by
  have e (a b) : clip a b (0 : TimeGroup G → ℂ) = 0 := by funext z; simp [clip]
  exact ⟨integrable_zero .., ⟨∅, by simp [e]⟩, fun _ => ⟨0, by simp [e]⟩⟩

lemma add (h : ClipBounds F) (k : ClipBounds H) : ClipBounds (F + H) := by
  have e (a b ρ t) : sample (clip a b (F + H)) ρ t =
      sample (clip a b F) ρ t + sample (clip a b H) ρ t := by
    rw [← sample_add (integrable_clip h.int ..) (integrable_clip k.int ..)]
    congr 1
    funext z
    simp only [clip, Pi.add_apply]
    split <;> simp
  refine ⟨h.int.add k.int, ?_, ?_⟩
  · classical
    obtain ⟨s, hs⟩ := h.tail
    obtain ⟨t, ht⟩ := k.tail
    refine ⟨s ∪ t, fun ρ hρ a b z => ?_⟩
    simp only [Finset.mem_union, not_or] at hρ
    rw [e, hs _ hρ.1, ht _ hρ.2, add_zero]
  · intro ρ
    obtain ⟨C, hC⟩ := h.decay ρ
    obtain ⟨D, hD⟩ := k.decay ρ
    refine ⟨C + D, fun a b t => ?_⟩
    rw [e]
    apply le_trans (mul_le_mul_of_nonneg_right (norm_add_le ..) (by positivity))
    rw [add_mul]
    exact add_le_add (hC ..) (hD ..)

end ClipBounds

end OAI.NumberTheory.Langlands.FundamentalCurve

end
end

/-! Truncation convergence for the spectral energy. -/

noncomputable section
namespace OAI.NumberTheory.Langlands.FundamentalCurve

open _root_.MeasureTheory TimeGroup Filter ArithmeticIntersections
open scoped Analysis.Langlands.Frobenius ENNReal Topology

variable {G : Type*} [Group G] [TopologicalSpace G] [IsTopologicalGroup G] [CompactSpace G]
  [MeasurableSpace G] [BorelSpace G]
  {F : TimeGroup G → ℂ} {M : UDual G → Measure ℝ}

/-- Simultaneous truncation limit of samples. -/
public lemma tendsto_clip_sample (h : Integrable F (kappa G)) (a : ℝ)
    (ρ : UDual G) (t : ℝ) :
    Tendsto (fun b => sample (clip a b F) ρ t) atTop (𝓝 (sample F ρ t)) := by
  simp_rw [sample_eq_fourier h, sample_eq_fourier (integrable_clip h a _)]
  let p : TimeMode G := (ρ, t)
  have hi := p.urep.integrable_fourier h
  refine tendsto_integral_filter_of_dominated_convergence _ ?_ ?_ hi.norm ?_
  · exact Eventually.of_forall fun b =>
      (p.urep.integrable_fourier (integrable_clip h a b)).aestronglyMeasurable
  · exact Eventually.of_forall fun b => ae_of_all _ fun z => by
      simp only [clip]
      split
      · exact le_rfl
      · simp
  · exact ae_of_all _ fun z => tendsto_const_nhds.congr' (by
      filter_upwards [eventually_gt_atTop (|z.1.toAdd - a|)] with b hb
      rw [clip, ite_eq_left hb])

private structure FinLim (u : ℝ → ℝ≥0∞) (v : ℝ≥0∞) : Prop where
  tend : Tendsto u atTop (𝓝 v)
  lt : ∀ b, u b < ∞
  lt' : v < ∞

private lemma FinLim.sum {ι : Type*} (s : Finset ι) (u : ι → ℝ → ℝ≥0∞) (v : ι → ℝ≥0∞)
    (h : ∀ i, FinLim (u i) (v i)) :
    FinLim (fun b => ∑ i ∈ s, u i b) (∑ i ∈ s, v i) where
  tend := tendsto_finsetSum _ fun i _ => (h i).tend
  lt b := ENNReal.sum_lt_top.mpr fun i _ => (h i).lt b
  lt' := ENNReal.sum_lt_top.mpr fun i _ => (h i).lt'

private lemma FinLim.const_mul {u : ℝ → ℝ≥0∞} {v c : ℝ≥0∞} (hc : c < ∞)
    (h : FinLim u v) : FinLim (fun b => c * u b) (c * v) where
  tend := ENNReal.Tendsto.mul tendsto_const_nhds (.inr h.lt'.ne) h.tend (.inr hc.ne)
  lt b := ENNReal.mul_lt_top hc (h.lt b)
  lt' := ENNReal.mul_lt_top hc h.lt'

public lemma hsSq_eq_sq_norm {ι : Type*} [Fintype ι] (x : Matrix ι ι ℂ) :
    hsSq x = ‖x‖ ^ 2 := (Matrix.frobenius_norm_sq _).symm

variable (h : ClipBounds F) (hm : ∀ ρ, Integrable (fun t => ((1 + |t|)⁻¹) ^ 2) (M ρ))
  (a : ℝ)
include h hm

private lemma finlim_one (ρ : UDual G) :
    FinLim (fun b => ∫⁻ t, ENNReal.ofReal (hsSq (sample (clip a b F) ρ t)) ∂M ρ)
      (∫⁻ t, ENNReal.ofReal (hsSq (sample F ρ t)) ∂M ρ) := by
  simp_rw [hsSq_eq_sq_norm]
  obtain ⟨C, hC⟩ := h.decay ρ
  let g := fun t : ℝ => ENNReal.ofReal (C ^ 2 * ((1 + |t|)⁻¹) ^ 2)
  have bd (b t) : ENNReal.ofReal (‖sample (clip a b F) ρ t‖ ^ 2) ≤ g t := by
    apply ENNReal.ofReal_le_ofReal
    rw [← mul_pow, ← div_eq_mul_inv]
    exact pow_le_pow_left₀ (norm_nonneg _) ((le_div_iff₀ (by positivity)).mpr (hC ..)) _
  have fg : ∫⁻ t, g t ∂M ρ < ∞ :=
    (hasFiniteIntegral_iff_ofReal (ae_of_all _ fun t => mul_nonneg (sq_nonneg _) (sq_nonneg _))).mp
      ((hm ρ).const_mul (C ^ 2)).hasFiniteIntegral
  have lt (t) := ENNReal.tendsto_ofReal
    ((tendsto_clip_sample h.int a ρ t).norm.pow 2)
  constructor
  · exact tendsto_lintegral_filter_of_dominated_convergence g
      (Eventually.of_forall fun b =>
        (((continuous_sample (integrable_clip h.int a b) ρ).norm.pow 2).measurable.ennreal_ofReal))
      (Eventually.of_forall fun b => ae_of_all _ (bd b)) fg.ne (ae_of_all _ lt)
  · exact fun b => (lintegral_mono (bd b)).trans_lt fg
  · exact (lintegral_mono fun t => le_of_tendsto' (lt t) (fun b => bd b t)).trans_lt fg

private lemma finlim_all :
    FinLim (fun b => spectralEnergy M (clip a b F)) (spectralEnergy M F) := by
  unfold spectralEnergy
  apply FinLim.const_mul ENNReal.ofReal_lt_top
  obtain ⟨s, hs⟩ := h.tail
  have hs' (ρ) (hn : ρ ∉ s) (t) : sample F ρ t = 0 :=
    tendsto_nhds_unique (tendsto_clip_sample h.int a ρ t)
      (tendsto_const_nhds.congr (fun b => (hs ρ hn a b t).symm))
  let u (ρ : UDual G) (H : TimeGroup G → ℂ) :=
    (ρ.dim : ℝ≥0∞) * ∫⁻ t, ENNReal.ofReal (hsSq (sample H ρ t)) ∂M ρ
  have cut (H) (hH : ∀ ρ ∉ s, ∀ t, sample H ρ t = 0) :
      ∑' ρ, u ρ H = ∑ ρ ∈ s, u ρ H := tsum_eq_sum fun ρ hn => by simp [u, hH ρ hn, hsSq_eq_sq_norm]
  change FinLim (fun b => ∑' ρ, u ρ (clip a b F)) (∑' ρ, u ρ F)
  simp_rw [cut _ hs', cut (clip a _ F) (fun ρ hn => hs ρ hn a _)]
  exact FinLim.sum s (fun ρ b => u ρ (clip a b F)) (fun ρ => u ρ F)
    fun ρ => FinLim.const_mul (by simp) (finlim_one h hm a ρ)

public lemma ClipBounds.tendsto_energy :
    Tendsto (fun b => spectralEnergy M (clip a b F)) atTop (𝓝 (spectralEnergy M F)) :=
  (finlim_all h hm a).tend

public lemma ClipBounds.clip_energy_lt_top (b) :
    spectralEnergy M (clip a b F) < ∞ :=
  (finlim_all h hm a).lt b

public lemma ClipBounds.energy_lt_top :
    spectralEnergy M F < ∞ :=
  (finlim_all h hm 0).lt'

end OAI.NumberTheory.Langlands.FundamentalCurve
