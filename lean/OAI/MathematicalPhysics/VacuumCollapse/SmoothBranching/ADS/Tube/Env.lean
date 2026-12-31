module

public import OAI.MathematicalPhysics.VacuumCollapse.SmoothBranching.ADS.Tube.Basic
public import OAI.MathematicalPhysics.VacuumCollapse.SmoothBranching.UltraJetIntegral
public import Mathlib.MeasureTheory.Integral.IntegrableOn
public import Mathlib.MeasureTheory.Measure.Lebesgue.Basic
import Mathlib.Analysis.SpecialFunctions.Pow.Integral

/-!
# Weighted integral estimates

Used in bounding primitives applied to the conormal profiles in tube
continuation.
-/

namespace OAI.MathematicalPhysics.VacuumCollapse.SmoothBranching.ADS.Tube

set_option autoImplicit false

public section

open Ultra CEFE
open scoped ContDiff FastInstances FastInstances.Normed Fleet
open MeasureTheory

section Envelope

variable {Y E : Type} [MeasurableSpace Y]
  [NormedAddCommGroup E] [NormedSpace ℝ E]
  {μ : Measure Y} {K : Hy (Set Y)} {β : Budget} {A : Hy ℝ}

/-- A nonnegative integrable weight on K with mass ≲ A. -/
structure Env (β : Budget) (μ : Measure Y) (K : Hy (Set Y)) (M : Hy (Y → ℝ))
    (A : Hy ℝ) : Prop where
  nn : Ev (∀ y ∈ K, 0 ≤ M y)
  int : Ev (IntegrableOn M K μ)
  mass : (∫ y in K, M y ∂μ) ≲[β] A

namespace Env

variable {M : Hy (Y → ℝ)} {B : Hy ℝ}

lemma mono (h : Env β μ K M A) (he : A ≲[β] B) : Env β μ K M B :=
  ⟨h.nn, h.int, h.mass.trans he⟩

lemma envelope [Nonempty Y] {f : Hy (Y → E)}
    (h : Env β μ K M A) (hK : Ev (MeasurableSet K))
    (hf : ∀ y : Hy Y, Ev (y ∈ K) → ‖f y‖ ≲[β] B * M y) :
    ‖∫ y in K, f y ∂μ‖ ≲[β] B * A := by
  obtain ⟨C, hb, hp, hC⟩ := β.uniform (· ∈ K) (fun y => ‖f y‖) (fun y => B * M y) hf
  refine .trans (β.of_at hb ?_) ((.refl B : B ≲[β] B).mul h.mass)
  filter_upwards [hp, hC, hK, h.nn, h.int] with i hp hC hK hn hi
  rw [abs_of_nonneg (norm_nonneg _), abs_mul]
  refine (norm_integral_le_of_norm_le (hi.const_mul (C * |B|)) ?_).trans ?_
  · filter_upwards [ae_restrict_mem hK] with y hy
    simpa only [abs_of_nonneg (norm_nonneg _), abs_mul, abs_of_nonneg (hn y hy),
      mul_assoc] using hC y hy
  · rw [integral_const_mul, ← mul_assoc]
    exact mul_le_mul_of_nonneg_left (le_abs_self _) (mul_nonneg hp.le (abs_nonneg _))

variable {ι : Type} [Fintype ι] [DecidableEq ι] {R x : Hy (ι → ℝ)}
variable [NormedAddCommGroup Y] [NormedSpace ℝ Y] [OpensMeasurableSpace Y]
  [IsFiniteMeasureOnCompacts μ]

lemma tilt {f : Hy ((ι → ℝ) → Y → E)}
    (h : Env β μ K M A) (hK : Ev (IsCompact K)) (hR : Ev (∀ i, R i ≠ 0))
    (hc : Ev (∀ y ∈ K, ContDiffAt ℝ ∞ (Function.uncurry f) (x,y)))
    (hf : ∀ y : Hy Y, Ev (y ∈ K) →
      TiltAt β (B * M y) R (fun z => f z y) x) :
    TiltAt β (B * A) R (fun z => ∫ y in K, f z y ∂μ) x := by
  refine ⟨hR, fun k => ?_, fun l => ?_⟩
  · filter_upwards [hK, hc] with i hK hc
    exact contDiffAt_infty.mp (contDiffAt_setIntegral_compact hK hc (by simp)) _
  let g : Hy (Y → E) := fun y => pds l (fun z => f z y) x
  rw [show (fun [UIdx] => B * A * (l.map R).prod) = _ from
    funext (fun _ => mul_right_comm ..)]
  refine .trans (.of_abs_le ?_) (h.envelope (f := g)
    (hK.mono fun hK => hK.measurableSet) ?_)
  · filter_upwards [hK, hc] with i hK hc
    rw [pds_setIntegral_compact hK l (fun y hy => contDiffAt_infty.mp (hc y hy) _)]
  · intro y hy
    simpa only [mul_right_comm] using (hf y hy).bound l

omit [NormedSpace ℝ Y] in
lemma unweighted {S : Set Y} (hS : IsCompact S) :
    Env β μ S (fun _ => 1) 1 :=
  ⟨.of_forall (fun _ _ => zero_le_one),
   .of_forall (continuousOn_const.integrableOn_compact hS), .const _⟩

lemma tilt_one {f : Hy ((ι → ℝ) → Y → E)}
    (h : Env β μ K M 1) (hK : Ev (IsCompact K)) (hR : Ev (∀ i, R i ≠ 0))
    (hc : Ev (ContDiff ℝ ∞ (Function.uncurry f)))
    (hf : ∀ y : Hy Y, Ev (y ∈ K) →
      TiltAt β (B * M y) R (fun z => f z y) x) :
    TiltAt β B R (fun z => ∫ y in K, f z y ∂μ) x := by
  simpa only [mul_one] using h.tilt hK hR (hc.mono fun hc _ _ => hc.contDiffAt) hf

end Env
end Envelope

namespace Env
variable [Setup]

private lemma raw_est [UIdx] (K : Set (V 2)) (hK : IsCompact K)
    {e : ℝ} (he : -2 ≤ e) (he' : e < 0) :
    ‖∫ y in K, (w + ‖y‖)⁻¹ ^ 2‖ ≤ w ^ e * ∫ y in K, ‖y‖ ^ (-(2+e)) := by
  have fin : Module.finrank ℝ (V 2) = 2 := by simp [V]
  have hi : LocallyIntegrable (fun y : V 2 => ‖y‖ ^ (-(2+e))) volume := by
    refine locallyIntegrable_of_norm_le_rpow (by omega)
      (C := 1) (α := 2 + e) (by rw [fin]; push_cast; linarith) ?_
      ((measurable_norm.pow_const _).aestronglyMeasurable)
    exact Filter.Eventually.of_forall fun y => by
      rw [one_mul, Real.norm_of_nonneg (by positivity)]
  rw [← integral_const_mul]
  refine norm_integral_le_of_norm_le ((hi.integrableOn_isCompact hK).const_mul _) ?_
  filter_upwards [Measure.ae_ne _ (0 : V 2)] with y hy
  have hw := wpos
  rw [Real.norm_of_nonneg (sq_nonneg _), inv_pow, ← Real.rpow_two, ← Real.rpow_neg (by positivity)]
  calc
    _ = (w+‖y‖)^e * (w+‖y‖)^(-(2+e)) := by
      rw [← Real.rpow_add (by positivity)]
      congr 1; ring
    _ ≤ _ := mul_le_mul
      (Real.rpow_le_rpow_of_nonpos hw (le_add_of_nonneg_right (norm_nonneg _)) he'.le)
      (Real.rpow_le_rpow_of_nonpos (norm_pos_iff.mpr hy) (le_add_of_nonneg_left hw.le) (by linarith))
      (by positivity) (wppos _).le

/-- The logarithmic mass can be absorbed in the budget. -/
lemma density (K : Set (V 2)) (hK : IsCompact K) :
    Env loss volume K (fun y => (w + ‖y‖)⁻¹ ^ 2) 1 := by
  refine ⟨.of_forall (fun _ _ => sq_nonneg _), .of_forall ?_, ?_⟩
  · intro _
    apply ContinuousOn.integrableOn_compact hK
    apply Continuous.continuousOn
    exact ((continuous_const.add continuous_norm).inv₀
      (fun y => (add_pos_of_pos_of_nonneg wpos (norm_nonneg y)).ne')).pow _
  · have s : Size 0 (∫ y in K, (w + ‖y‖)⁻¹ ^ 2) := by
      refine size_of_lt fun c hc => ?_
      refine Size.mono ?_ (le_max_right (-2) c)
      refine Size.smaller ?_ (.of_le (.of_forall (norm_nonneg _))
        (.of_forall (raw_est K hK (le_max_left _ c) (max_lt (by norm_num) hc))))
      simpa only [add_zero] using (Size.wp (max (-2) c)).product (Size.const _)
    simpa only [Real.rpow_zero] using Size.real.mp s

lemma density_sub (K : Set (V 2)) (hK : IsCompact K) (p : Hy (V 2))
    {C : ℝ} (hp : Ev (‖p‖ ≤ C)) :
    Env loss volume K (fun y => (w + ‖y-p‖)⁻¹ ^ 2) 1 := by
  refine ⟨.of_forall (fun _ _ => sq_nonneg _), .of_forall ?_, ?_⟩
  · intro i
    apply ContinuousOn.integrableOn_compact hK
    apply Continuous.continuousOn
    exact ((continuous_const.add (continuous_id.sub continuous_const).norm).inv₀
      (fun y => (add_pos_of_pos_of_nonneg wpos (norm_nonneg (y-p))).ne')).pow _
  · obtain ⟨M,hM⟩ := hK.exists_bound_of_continuousOn continuousOn_id
    have h := density _ (isCompact_closedBall (0 : V 2) (M+C))
    refine .trans (.of_le
      (.of_forall (integral_nonneg (fun _ => sq_nonneg _))) ?_) h.mass
    filter_upwards [hp, h.int] with i hp hi
    have e := (measurePreserving_add_right volume (-p)).setIntegral_image_emb
      (MeasurableEquiv.addRight (-p)).measurableEmbedding (fun y => (w+‖y‖)⁻¹ ^ 2) K
    simp only [sub_eq_add_neg, ← e]
    refine setIntegral_mono_set hi (.of_forall (fun _ => sq_nonneg _)) (.of_forall ?_)
    rintro _ ⟨x,hx,rfl⟩
    apply Metric.mem_closedBall.mpr
    rw [dist_zero_right]
    exact (norm_sub_le x p).trans (add_le_add (hM x hx) hp)

end Env

lemma Env.travel (β : Budget) {D L : Hy ℝ} (hD : Ev (0 < D)) (hL : Ev (0 ≤ L)) :
    Env β volume (Set.Icc 0 L) (fun t => (D+t)⁻¹ ^ 2) D⁻¹ := by
  have hi : Ev (IntegrableOn (fun t => (D+t)⁻¹ ^ 2) (Set.Icc 0 L) volume) := by
    filter_upwards [hD] with i hD
    apply ContinuousOn.integrableOn_compact isCompact_Icc
    exact ((continuousOn_const.add continuousOn_id).inv₀
      (fun t ht => (add_pos_of_pos_of_nonneg hD ht.1).ne')).pow _
  refine ⟨.of_forall (fun _ _ => sq_nonneg _), hi,
    .of_le (.of_forall (integral_nonneg (fun _ => sq_nonneg _))) ?_⟩
  filter_upwards [hD, hL, hi] with i hD hL hi
  have der (t : ℝ) (ht : t ∈ Set.uIcc 0 L) :
      HasDerivAt (fun x => -(D+x)⁻¹) ((D+t)⁻¹ ^ 2) t := by
    rw [Set.uIcc_of_le hL] at ht
    have h := ((hasDerivAt_id t).const_add D).inv
      (add_pos_of_pos_of_nonneg hD ht.1).ne'
    refine h.neg.congr_deriv ?_
    simp [inv_pow, neg_div]
  rw [integral_Icc_eq_integral_Ioc, ← intervalIntegral.integral_of_le hL,
    intervalIntegral.integral_eq_sub_of_hasDerivAt der
      ((intervalIntegrable_iff_integrableOn_Icc_of_le hL).mpr hi),
    add_zero, sub_neg_eq_add]
  exact add_le_of_nonpos_left (neg_nonpos.mpr (by positivity))

end

end OAI.MathematicalPhysics.VacuumCollapse.SmoothBranching.ADS.Tube
