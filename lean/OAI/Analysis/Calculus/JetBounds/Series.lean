module

import OAI.Analysis.NormEstimates.ProductBound.FiniteProduct
public import OAI.Analysis.Calculus.JetBounds.Special
public import OAI.Analysis.Calculus.JetBounds.Integral
public import OAI.Analysis.Fourier.Quadrature.TrapezoidalRule
public import OAI.Analysis.Calculus.JetBounds.Interpolation
public import Mathlib.Analysis.PSeries
import Mathlib.Analysis.Normed.Operator.Prod


open OAI.Analysis.Fourier.Quadrature OAI.Analysis.NormEstimates

namespace OAI.Analysis.Calculus

public noncomputable section

open Filter Set
open scoped Topology ContDiff FastNormed

namespace JetBounds

open _root_.MeasureTheory

section

variable {E F : Type*} [NormedAddCommGroup E] [NormedSpace ℝ E]
  [NormedAddCommGroup F] [NormedSpace ℝ F]

variable {k : ℕ} {σ r s : ℝ}
variable {f : E → F} {S : Set E} {x : E}

theorem JetBoundOn.tsum [CompleteSpace F] {ι : Type*} [Countable ι] {f : ι → E → F} {A : ι → ℝ}
    (hS : IsOpen S) (hr : 0 < r) (hA : Summable A) (hf : ∀ n, JetBoundOn k σ r (f n) S (A n)) :
    JetBoundOn k σ r (fun y => ∑' n, f n y) S (∑' n, A n) := by
  let : TopologicalSpace ι := ⊥
  have : DiscreteTopology ι := ⟨rfl⟩
  borelize ι
  have hi := integrable_count_iff.mpr hA.norm
  have hs := smoothIntegrand_of_jetNorm hS hr hi (Eventually.of_forall hf)
    (fun _ _ _ _ => continuous_of_discreteTopology.aestronglyMeasurable)
  intro x hx
  have ha := (SmoothIntegrand.integralJetAt hs hx).bound (σ := σ) (r := r) hi
    (Eventually.of_forall fun n => hf n x hx)
  have h : (∫ n, A n ∂Measure.count) = ∑' n, A n := by
    simpa [measureReal_def] using integral_countable hi
  rw [← h]
  refine ha.congr (eventually_of_mem (hS.mem_nhds hx) fun y hy => ?_)
  symm
  simpa [measureReal_def] using integral_countable (hs.integrable hy)

/-! ## Analytic functions -/

section Power

variable [CompleteSpace F]

theorem jetNorm_power_series {p : FormalMultilinearSeries ℝ E F} {R : ENNReal}
    (hf : HasFPowerSeriesOnBall f p x R) (hR : ENNReal.ofReal r < R)
    {y : E} (hs : 0 < s) (hy : dist y x + s < r) :
    JetBoundAt k σ s f y (∑' n, ‖p n‖ * r ^ n) := by
  have hr : 0 ≤ r := (add_nonneg dist_nonneg hs.le).trans hy.le
  let S := Metric.ball x (r - s)
  have hy' : y ∈ S := Metric.mem_ball.mpr (lt_sub_iff_add_lt.mpr hy)
  let g n z := p n fun _ => z - x
  have hg (n) : JetBoundOn k σ s (g n) S (‖p n‖ * r ^ n) := by
    intro z hz
    have h : JetBoundAt k σ s (fun w => w - x) z r := by
      simp_rw [sub_eq_neg_add]
      exact JetBoundAt.id.shift.weaken (by
        rw [← sub_eq_neg_add, ← dist_eq_norm, max_eq_right hs.le]
        exact (lt_sub_iff_add_lt.mp (Metric.mem_ball.mp hz)).le)
    simpa [g] using (JetBoundAt.const (p n)).multi
      (g := fun _ w => w - x) (B := fun _ => r) (fun _ => h)
  have ha : Summable (fun n => ‖p n‖ * r ^ n) := by
    simpa [hr] using p.summable_norm_mul_pow (r := r.toNNReal) (hR.trans_le hf.r_le)
  refine (JetBoundOn.tsum Metric.isOpen_ball hs ha hg y hy').congr ?_
  filter_upwards [Metric.isOpen_ball.mem_nhds hy'] with z hz
  have hm : z - x ∈ Metric.eball 0 R := by
    rw [Metric.mem_eball, edist_dist, dist_zero_right, ← dist_eq_norm]
    exact (ENNReal.ofReal_le_ofReal ((Metric.mem_ball.mp hz).le.trans
      (sub_le_self r hs.le))).trans_lt hR
  simpa [g] using (hf.hasSum hm).tsum_eq.symm

theorem jetNorm_analytic (hf : AnalyticAt ℝ f x) :
    ∃ r > 0, ∃ A, ∀ᶠ y in 𝓝 x, ∀ k, JetBoundAt k 1 r f y A := by
  obtain ⟨p, R, h⟩ := hf
  obtain ⟨r, hr, hR⟩ := ENNReal.lt_iff_exists_nnreal_btwn.mp h.r_pos
  have hr' : 0 < (r : ℝ) := by exact_mod_cast hr
  refine ⟨r / 2, half_pos hr', ∑' n, ‖p n‖ * (r : ℝ) ^ n, ?_⟩
  filter_upwards [Metric.ball_mem_nhds x (half_pos hr')] with y hy k
  exact jetNorm_power_series h (by simpa) (half_pos hr') (by linarith [Metric.mem_ball.mp hy])

end Power

theorem jetNorm_of_omega (hf : ContDiffAt ℝ ω f x) :
    ∃ r > 0, ∃ A, ∀ᶠ y in 𝓝 x, ∀ k, JetBoundAt k 1 r f y A := by
  let L : F →ₗᵢ[ℝ] UniformSpace.Completion F := UniformSpace.Completion.toComplₗᵢ
  obtain ⟨r, hr, A, h⟩ := jetNorm_analytic ((L.toContinuousLinearMap.analyticAt _).comp hf.analyticAt)
  refine ⟨r, hr, A, ?_⟩
  filter_upwards [h, hf.eventually (by simp)] with y hy hf' k
  have hs : ContDiffAt ℝ k f y := hf'.of_le le_top
  exact ⟨hs, (jetNorm_map_isometry L hs).ge.trans (hy k).le⟩

end

/-!
## Regularity from bounds on pure derivatives

For complex functions of `(x,z)` periodic in the real variable `z`, we
estimate the joint jet of order `k` by horizontal-only and vertical-only
jets through a few extra orders (`jetOn_periodic`).

Use Fourier series in `z`. At frequency `n` the coefficient is small by
vertical regularity, while its derivatives are bounded by horizontal
regularity. At scale `~ 1/|n|`, its jet is thus small by interpolation,
and remodulating costs little. Returning to unit jet radius uses up powers
of `n`, but enough decay remains for absolute summation.
-/

open Complex

variable {E : Type*} [NormedAddCommGroup E] [NormedSpace ℝ E]
  {k : ℕ}

namespace Mixed

open scoped Real

private def w (n : ℤ) := max 1 |(n : ℝ)|

private lemma w1 (n : ℤ) : 1 ≤ w n := le_max_left _ _

private lemma w_eq {n : ℤ} (hn : n ≠ 0) : w n = |(n : ℝ)| :=
  max_eq_right (by exact_mod_cast (Int.add_one_le_iff.mpr (abs_pos.mpr hn)))

private lemma summable_w : Summable (fun n => 1 / w n ^ 2) := by
  apply (Real.summable_one_div_int_pow.mpr (by decide : 1 < 2)).congr_cofinite
  filter_upwards [eventually_cofinite_ne (0 : ℤ)] with n hn
  rw [w_eq hn, sq_abs]

variable {B : ℝ} {f : E × ℝ → ℂ}

private def coeff (f : E × ℝ → ℂ) (n : ℤ) (x : E) :=
  fourierCoeffOn zero_lt_one (fun z => f (x, z)) n

private def term (f : E × ℝ → ℂ) (n : ℤ) (y : E × ℝ) :=
  coeff f n y.1 * fourier n (y.2 : AddCircle (1 : ℝ))

private lemma jetNorm_fourier (n : ℤ) :
    JetBoundOn k 1 (w n)⁻¹ (fun y : E × ℝ => fourier n (y.2 : AddCircle (1 : ℝ))) univ
      (Real.exp (2 * π)) := by
  let L := ContinuousLinearMap.snd ℝ E ℝ
  have e (y : E × ℝ) : fourier n (y.2 : AddCircle (1 : ℝ)) = exp (I * ↑(2 * π * n * L y)) := by
    rw [fourier_coe_apply, ofReal_one, div_one]
    change _ = exp (I * ↑(2 * π * n * y.2))
    push_cast
    rw [mul_comm (2 * _) I]
    simp only [mul_assoc]
  simp_rw [e]
  intro y _
  apply jetAt_wave
  have hn : 0 < w n := zero_lt_one.trans_le (w1 _)
  rw [max_eq_right (inv_nonneg.mpr hn.le), abs_mul, abs_of_pos Real.two_pi_pos, mul_assoc]
  apply mul_le_of_le_one_right Real.two_pi_pos.le
  rw [← mul_assoc]
  exact ProductBound.le_one (by rw [mul_inv_le_iff₀ hn, one_mul]; exact le_max_right ..)
    (norm_nonneg _) (ContinuousLinearMap.norm_snd_le ..)

variable [FiniteDimensional ℝ E]
  (hh : ∀ z, JetBoundOn k 1 1 (fun x => f (x, z)) univ B)
  (hv : ∀ x, JetBoundOn k 1 1 (fun z => f (x, z)) univ B)
  (hp : ∀ x, Function.Periodic (fun z => f (x, z)) 1)
include hh hv

private lemma jetNorm_coeff (n : ℤ) : JetBoundOn k 1 1 (coeff f n) univ B := by
  let χ (z : ℝ) := fourier (-n) (z : AddCircle (1 : ℝ))
  have eq : coeff f n = fun x => ∫ z in Ioc 0 1, χ z • f (x, z) := by
    funext x
    rw [coeff, fourierCoeffOn_eq_integral, sub_zero, div_one, one_smul,
      intervalIntegral.integral_of_le zero_le_one]
  rw [eq]
  refine (jetOn_integral (μ := volume.restrict (Ioc 0 1)) (A := fun _ => B)
    (f := fun z x => χ z • f (x, z)) isOpen_univ zero_lt_one (integrable_const _) ?_ ?_).weaken ?_
  · exact .of_forall fun z => ((hh z).const_smul (χ z)).weaken (by
      unfold χ; rw [fourier_apply, Circle.norm_coe, one_mul])
  · intro x _
    have hc : Continuous χ := (fourier _).continuous.comp (AddCircle.continuous_mk' _)
    exact (hc.smul (hv x).contDiff.continuous).aestronglyMeasurable
  · simp

include hp

private lemma jetNorm_coeff_decay (n : ℤ) :
    JetBoundOn k 1 (w n)⁻¹ (coeff f n) univ
      (interpCost 1 ^ k * (B * k.factorial / w n ^ k)) := by
  have j := jetNorm_coeff hh hv n
  have hB : B ≤ B * k.factorial :=
    le_mul_of_one_le_right (j.nonneg univ_nonempty) (by exact_mod_cast Nat.factorial_pos k)
  have hs (x : E) : ‖coeff f n x‖ ≤ B * k.factorial / w n ^ k := by
    by_cases hn : n = 0
    · subst n
      simpa [w] using (j x trivial).norm_le.trans hB
    rw [w_eq hn]
    apply coeff_decay (hv x).contDiff (hp x) _ hn
    intro z
    simpa only [max_self, Real.rpow_one, one_pow, div_one,
      norm_iteratedFDeriv_eq_norm_iteratedDeriv]
      using (hv x z trivial).iter_le zero_lt_one le_rfl
  have hn := zero_lt_one.trans_le (w1 n)
  intro x _
  convert JetBoundOn.interp_scale (f := coeff f n) (x := x) (fun y _ => j y trivial) zero_lt_one
    (fun y _ => hs y) (inv_pos.mpr hn) (inv_le_one_of_one_le₀ (w1 n)) (by
      rw [inv_pow, div_eq_inv_mul]
      gcongr) using 1
  rw [mul_one]

private def cost (k : ℕ) : ℝ := interpCost 1 ^ k * k.factorial * Real.exp (2 * π)

private lemma jetNorm_term {l : ℕ} (hl : k = l + 2) (n : ℤ) :
    JetBoundOn l 1 1 (term f n) univ (cost k * (1 / w n ^ 2) * B) := by
  let L := ContinuousLinearMap.fst ℝ E ℝ
  have hn := zero_lt_one.trans_le (w1 n)
  have hL : ‖L‖ * (w n)⁻¹ ≤ (w n)⁻¹ :=
    mul_le_of_le_one_left (inv_nonneg.mpr hn.le) (ContinuousLinearMap.norm_fst_le ..)
  intro y _
  have j := (jetNorm_coeff_decay hh hv hp n (L y) trivial).precomp L hL
  have h := ((j.mul (jetNorm_fourier n y trivial)).order (show l ≤ k by omega)).scale (w1 n)
  rw [mul_inv_cancel₀ hn.ne'] at h
  refine h.weaken (le_of_eq ?_)
  rw [show w n ^ k = w n ^ l * w n ^ 2 from hl ▸ pow_add _ _ _]
  unfold cost
  field_simp

end Mixed

open Mixed

/-- Pure to joint regularity, using Fourier decomposition in a periodic variable. -/
theorem jetOn_periodic [FiniteDimensional ℝ E] (k : ℕ) :
    ∃ C : ℝ, ∀ B : ℝ, ∀ f : E × ℝ → ℂ,
      (∀ z, JetBoundOn (k + 2) 1 1 (fun x => f (x, z)) univ B) →
      (∀ x, JetBoundOn (k + 2) 1 1 (fun z => f (x, z)) univ B) →
      (∀ x, Function.Periodic (fun z => f (x, z)) 1) →
      JetBoundOn k 1 1 f univ (C * B) := by
  refine ⟨cost (k + 2) * ∑' n, 1 / w n ^ 2, fun B f hh hv hp => ?_⟩
  have h := jetNorm_term hh hv hp (l := k) rfl
  have hs := (summable_w.hasSum.mul_left (cost (k + 2))).mul_right B
  have eq : f = fun y => ∑' n, term f n y := by
    ext y : 1
    refine (periodic_hasSum (hv y.1).contDiff.continuous (hp y.1)
      (hs.summable.of_norm_bounded (fun n => ?_)) y.2).tsum_eq.symm
    simpa only [term, coeff, norm_mul, fourier_apply, Circle.norm_coe, mul_one]
      using (h n y trivial).norm_le
  rw [eq, ← hs.tsum_eq]
  exact JetBoundOn.tsum isOpen_univ zero_lt_one hs.summable h

end JetBounds

end

end OAI.Analysis.Calculus
