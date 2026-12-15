module

public import Mathlib.MeasureTheory.Integral.IntervalIntegral.Basic
import Mathlib.MeasureTheory.Function.ContinuousMapDense

public section
noncomputable section
set_option autoImplicit false

namespace OAI.NumberTheory.Beal.LocalModel.BoseImpl

open Set Filter Real
open scoped Topology

open MeasureTheory
open scoped ENNReal

variable {Z : Type*} {l : Filter Z} {ν : Z → Measure ℝ} {ρ : Measure ℝ} {f : ℝ → ℝ}

private theorem cell (hf : Integrable f) (hρ : ρ ≤ volume)
    {a b ε : ℝ} (hab : a ≤ b) (he : 0 ≤ ε) (hm : ∀ x ∈ Ioc a b, dist (f x) (f a) ≤ ε) :
    dist (∫ x in a..b, f x ∂ρ) (ρ.real (Ioc a b) * f a) ≤ ε * (b - a) := by
  have hvol : volume (Ioc a b) < ∞ := by simp
  have hfin := lt_of_le_of_lt (hρ _) hvol
  rw [intervalIntegral.integral_of_le hab, dist_eq_norm, ← smul_eq_mul, ← setIntegral_const,
    ← integral_sub (hf.mono_measure hρ).integrableOn (integrableOn_const hfin.ne)]
  simp only [dist_eq_norm] at hm
  refine (norm_setIntegral_le_of_norm_le_const hfin hm).trans
    (mul_le_mul_of_nonneg_left ?_ he)
  calc
    _ ≤ volume.real (Ioc a b) := ENNReal.toReal_mono hvol.ne (hρ _)
    _ = b - a := volume_real_Ioc.trans (max_eq_left (sub_nonneg.mpr hab))

variable (hν : ∀ᶠ i in l, ν i ≤ volume) (hρ : ρ ≤ volume)
    (h : ∀ a b : ℝ, a < b →
      Tendsto (fun i => (ν i).real (Ioc a b)) l (𝓝 (ρ.real (Ioc a b))))

include hν hρ h

private theorem interval (hf : Integrable f) (hc : UniformContinuous f)
    {a b ε : ℝ} (hab : a < b) (he : 0 < ε) :
    ∀ᶠ i in l, dist (∫ x in a..b, f x ∂(ν i)) (∫ x in a..b, f x ∂ρ) < ε * (b-a) := by
  have he3 : 0 < ε / 3 := by positivity
  obtain ⟨δ, hδ, hcont⟩ := Metric.uniformContinuous_iff.mp hc _ he3
  obtain ⟨n, hn⟩ := pow_unbounded_of_one_lt ((b-a)/δ) (show (1:ℝ) < 2 by norm_num)
  rw [div_lt_iff₀ hδ] at hn
  induction n generalizing a b with
  | zero =>
    rw [pow_zero, one_mul] at hn
    have hm (x : ℝ) (hx : x ∈ Ioc a b) : dist (f x) (f a) ≤ ε / 3 := by
      apply le_of_lt; apply hcont
      rw [Real.dist_eq, abs_of_pos (sub_pos.mpr hx.1)]
      linarith [hx.2]
    filter_upwards [hν, (Metric.tendsto_nhds.mp ((h a b hab).mul_const (f a))) _
      (mul_pos he3 (sub_pos.mpr hab))] with i hi hsmall
    apply (dist_triangle4 _ ((ν i).real (Ioc a b) * f a) (ρ.real (Ioc a b) * f a) _).trans_lt
    rw [dist_comm _ (∫ x in a..b, f x ∂ρ)]
    linarith [cell hf hi hab.le he3.le hm, cell hf hρ hab.le he3.le hm]
  | succ n ih =>
    let m := (a+b)/2
    rw [pow_succ] at hn
    filter_upwards [hν,
      ih (show a < m by dsimp [m]; linarith) (by dsimp [m]; linarith),
      ih (show m < b by dsimp [m]; linarith) (by dsimp [m]; linarith)]
      with i hi hi₁ hi₂
    have add {μ : Measure ℝ} (hμ : μ ≤ volume) :=
      intervalIntegral.integral_add_adjacent_intervals (a := a) (b := m) (c := b)
        (hf.mono_measure hμ).intervalIntegrable (hf.mono_measure hμ).intervalIntegrable
    rw [← add hi, ← add hρ]
    apply (dist_add_add_le ..).trans_lt
    calc
      _ < _ := add_lt_add hi₁ hi₂
      _ = _ := by ring

private theorem compact (hf : Integrable f) (hc : Continuous f) (hk : HasCompactSupport f)
    {ε : ℝ} (he : 0 < ε) :
    ∀ᶠ i in l, dist (∫ x, f x ∂(ν i)) (∫ x, f x ∂ρ) < ε := by
  obtain ⟨r, hr, hs⟩ := hk.isCompact.isBounded.subset_ball_lt 0 0
  have lt : -r < r := by linarith
  have e (μ : Measure ℝ) : (∫ x in (-r)..r, f x ∂μ) = ∫ x, f x ∂μ := by
    rw [intervalIntegral.integral_of_le lt.le]
    refine setIntegral_eq_integral_of_forall_compl_eq_zero fun x hx => ?_
    by_contra hfx
    have := hs (subset_tsupport _ hfx)
    rw [Metric.mem_ball, Real.dist_eq, sub_zero, abs_lt] at this
    exact hx ⟨this.1, this.2.le⟩
  simpa only [e, div_mul_cancel₀ _ (sub_pos.mpr lt).ne'] using
    interval hν hρ h hf (hk.uniformContinuous_of_continuous hc) lt
      (div_pos he (sub_pos.mpr lt))

/-- Extend convergence of interval measures, under domination by volume,
to all L¹ test functions. -/
theorem weak_of_Ioc (hf : Integrable f) :
    Tendsto (fun i => ∫ x, f x ∂(ν i)) l (𝓝 (∫ x, f x ∂ρ)) := by
  refine Metric.tendsto_nhds.mpr fun ε he => ?_
  have he3 : 0 < ε / 3 := by positivity
  obtain ⟨g,hk,herr,hc,hg⟩ := hf.exists_hasCompactSupport_integral_sub_le he3
  have err {μ : Measure ℝ} (hμ : μ ≤ volume) :
      dist (∫ x, f x ∂μ) (∫ x, g x ∂μ) ≤ ε / 3 := by
    rw [dist_eq_norm, ← integral_sub (hf.mono_measure hμ) (hg.mono_measure hμ)]
    exact (norm_integral_le_integral_norm _).trans
      ((integral_mono_measure hμ (.of_forall fun _ => norm_nonneg _) (hf.sub hg).norm).trans herr)
  filter_upwards [hν, compact hν hρ h hg hc hk he3] with i hi hsmall
  apply (dist_triangle4 _ (∫ x, g x ∂(ν i)) (∫ x, g x ∂ρ) _).trans_lt
  rw [dist_comm _ (∫ x, f x ∂ρ)]
  linarith [err hi, err hρ]

end OAI.NumberTheory.Beal.LocalModel.BoseImpl
