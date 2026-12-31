module

public import OAI.NumberTheory.Langlands.BlochKato.TP.EdgeCalc.Optic
import OAI.NumberTheory.Langlands.ArithmeticIntersections.SpectralEnergy
import OAI.NumberTheory.Langlands.FrequencyBound.FrequencyBasic
import Mathlib.Topology.Algebra.Group.SubmonoidClosure

/-!
# Echo: translating one summand to the remote left preserving tiny energy
-/

@[expose] public noncomputable section

namespace OAI.NumberTheory.Langlands.BlochKato.TP.EdgeCalc

open Analysis.Langlands

open scoped NNReal

open _root_.MeasureTheory TimeGroup ArithmeticIntersections FundamentalCurve
open scoped ENNReal

open Filter _root_.Topology
-- (timeChar on Multiplicative ℝ)
open scoped Frobenius

section
variable {B : Base} (T : Tower B)

def echo (G : Profile T.K) (n : ℕ) : Profile T.K :=
  (Real.exp (n/2)).toNNReal • G.right (Multiplicative.ofAdd (-(n:ℝ)),1)

private lemma sample_echo (G : Profile T.K) (n) (ρ) (t) :
    sample (optic T (echo T G n)) ρ t =
      timeChar (-t) (.ofAdd 1)^n • sample (optic T G) ρ t := by
  have e : optic T (echo T G n) = (fun x ↦ optic T G (x*(Multiplicative.ofAdd (n:ℝ),(1:T.K)))) := by
    rw [echo, optic_smul, optic_right, smul_smul]
    have c : ((Real.exp (n/2)).toNNReal : ℂ) * (Real.exp (1/2 * -(n:ℝ)):ℂ) = 1 := by
      norm_cast
      rw [Real.coe_toNNReal _ (by positivity), ← Real.exp_add]
      push_cast
      ring_nf
      exact Real.exp_zero
    erw [c, one_smul]
    simp
  erw [e, sample_mul_right (optic_integrable T G), TimeMode.ρ_apply]
  have : Multiplicative.ofAdd (1:ℝ)^n = .ofAdd n :=
    Multiplicative.toAdd.injective (by simp)
  simp [← map_pow, this]

end

private lemma tail {ι : Type*} {a : ℕ → ι → ℝ≥0∞} {b c : ι → ℝ≥0∞}
    {l : Filter ℕ} (h : ∀ i, Tendsto (a · i) l (𝓝 (b i))) (hc : ∑' i, c i ≠ ∞)
    (hca : ∀ n i, a n i ≤ c i) {ε : ℝ≥0∞} (hb : ∑' i, b i < ε) :
    ∀ᶠ n in l, ∑' i, a n i < ε := by
  have tend := (tendsto_const_nhds (x := ∑' i, b i)).add
    (ENNReal.tendsto_tsum_compl_atTop_zero hc)
  rw [add_zero] at tend
  obtain ⟨s, hs⟩ := (tend.eventually (gt_mem_nhds hb)).exists
  have hs' : ∑ i ∈ s, b i + ∑' i : ↥((s : Set ι)ᶜ), c i < ε :=
    lt_of_le_of_lt (add_le_add (ENNReal.sum_le_tsum _) le_rfl) hs
  filter_upwards [((tendsto_finsetSum s fun i _ ↦ h i).add_const _).eventually
    (gt_mem_nhds hs')] with n hn
  rw [← ENNReal.sum_add_tsum_compl s]
  exact lt_of_le_of_lt (add_le_add le_rfl (ENNReal.tsum_le_tsum fun _ ↦ hca ..)) hn

variable [HaveWave] {B : Base} [B.Valid] (T : Tower B) [T.Valid]

lemma echo_exists (F G : Profile T.K) (hf : light T F ≠ ∞) (hg : light T G ≠ ∞)
    {ε} (h : light T (F + G) < ε) (N : ℕ) :
    ∃ n ≥ N, light T (F + echo T G n) < ε := by
  let w (ρ : UDual T.K) (t : ℝ) :=
    ENNReal.ofReal (1/(4*Real.pi)) * (ρ.dim : ℝ≥0∞) *
      ENNReal.ofReal (2*Real.pi/(ρ.dim:ℝ)) * Wave.freq ρ {t}
  let b (F : Profile T.K) (i : UDual T.K × ℝ) :=
    w i.1 i.2 * ‖sample (optic T F) i.1 i.2‖ₑ ^ 2
  have hb (ρ : UDual T.K) := Wave.Laws.spectral.bound ρ
  have eq (F : Profile T.K) : light T F = ∑' i, b F i := by
    unfold b
    rw [light_eq, spectralEnergy_eq, ← ENNReal.tsum_mul_left, ENNReal.tsum_prod']
    refine tsum_congr fun ρ ↦ ?_
    rw [Tower.edgeMeasure, lintegral_smul_measure, (hb ρ).eq_sum, lintegral_sum_measure]
    simp_rw [lintegral_smul_measure, lintegral_dirac, smul_eq_mul, w, mul_assoc]
    rw [ENNReal.tsum_mul_left, ENNReal.tsum_mul_left, ENNReal.tsum_mul_left]
  let x (t : ℝ) : Circle := ⟨timeChar (-t) (.ofAdd 1), mem_sphere_zero_iff_norm.mpr (by simp)⟩
  let l := atTop ⊓ comap (x^· : ℕ → _) (𝓝 1)
  have : l.NeBot := by
    unfold l
    rw [neBot_inf_comap_iff_map, inf_comm]
    exact mapClusterPt_one_atTop_pow x
  suffices ∀ᶠ n in l, light T (F + echo T G n) < ε from
    (((eventually_ge_atTop N).filter_mono inf_le_left).and this).exists
  simp_rw [eq]
  rw [eq] at h
  refine tail (c := fun i ↦ 2 * b F i + 2 * b G i) ?_ ?_ ?_ h
  · rintro ⟨ρ,t⟩
    have hu : Tendsto (x^·) l (𝓝 1) := tendsto_iff_comap.mpr inf_le_right
    have he : Tendsto (fun n ↦ timeChar (-t) (.ofAdd 1)^n) l (𝓝 1) := by
      have hc : Continuous (fun z : Circle ↦ (z : ℂ)) := by fun_prop
      have hy : Tendsto (fun n ↦ x t ^ n) l (𝓝 1) := by
        simpa only [Pi.pow_apply, Pi.one_apply] using (tendsto_pi_nhds.mp hu t)
      simpa [Function.comp_def, x] using! hc.continuousAt.tendsto.comp hy
    have hw : w ρ t ≠ ∞ := by have := (hb ρ).measure_singleton_ne_top t; unfold w; finiteness
    simp_rw [b, optic_add, sample_add (optic_integrable ..) (optic_integrable ..), sample_echo]
    refine (ENNReal.continuous_const_mul hw).continuousAt.tendsto.comp ?_
    apply (ENNReal.continuous_pow 2).continuousAt.tendsto.comp
    simpa using ((he.smul_const (sample (optic T G) ρ t)).const_add
      (sample (optic T F) ρ t)).enorm
  · rw [ENNReal.tsum_add, ENNReal.tsum_mul_left, ENNReal.tsum_mul_left, ← eq, ← eq]
    finiteness
  · rintro n ⟨ρ,t⟩
    unfold b
    rw [optic_add, sample_add (optic_integrable ..) (optic_integrable ..), sample_echo]
    apply le_trans (mul_le_mul_right (pair_le ..) _)
    apply le_of_eq
    have : ‖timeChar (-t) (.ofAdd 1)‖ₑ = 1 := by simp [← ofReal_norm]
    simp [enorm_smul, this]
    ring

end OAI.NumberTheory.Langlands.BlochKato.TP.EdgeCalc
