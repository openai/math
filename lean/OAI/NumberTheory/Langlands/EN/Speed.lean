module

public import OAI.NumberTheory.Langlands.EN.Metric
public import OAI.NumberTheory.Langlands.BT.AptAPI
import OAI.NumberTheory.Langlands.EN.RampEnergy.RampRigidity
import OAI.NumberTheory.Langlands.EntropyGeoMetric
import OAI.Geometry.Langlands.RelativeDisplacement
import OAI.NumberTheory.Langlands.CAT0Basic
import Mathlib.MeasureTheory.Function.L2Space

/-!
# Emitter metric identification

EN2: Recovering speeds along segments from length and sorting.
Here we use the near-end perturbation version.
-/

noncomputable section

namespace OAI.NumberTheory.Langlands.EN
namespace Em

open Geometry.Langlands

open MeasureTheory BT Ramp

variable {K : LabelKit} {G : Geo K} {A : ALab K}
variable [EmCore G] [AptAPI.{0}] (x y : Em G A)

omit [AptAPI.{0}] in
private theorem vertical (x : Em G A) (a b : ℝ) {t} (ht : 0 ≤ t) (ht' : t ≤ 1) :
    interp (shift x a) (shift x b) t = shift x ((1-t)*a+t*b) := by
  apply Em.ext
  rw [state_interp, state_shift, state_shift, state_shift,
    interp_warm _ _ _ _ ht ht', interp_self]

/-- Straightness in a two-point apartment, for the emitter metric. -/
private theorem straight (f g : Ramp) {t} (ht : 0 ≤ t) (ht' : t ≤ 1) :
    apt x y (f.mix g t) = interp (apt x y f) (apt x y g) t := by
  apply le_antisymm
  · refine (isLUB_apt ..).2 ?_
    rintro _ ⟨s, rfl⟩
    refine le_trans ?_ (interp_mono ((isLUB_apt x y f).1 (Set.mem_range_self s))
      ((isLUB_apt x y g).1 (Set.mem_range_self s)) t)
    have e (a : ℝ) : shift x a ⊓ shift y (a-s) = shift (x ⊓ shift y (-s)) a := by
      rw [shift_inf, shift_shift, show -s+a = a-s by ring]
    dsimp only
    rw [e, e, e, vertical _ _ _ ht ht', mix_apply _ _ ht ht']
  · refine (isGLB_apt ..).2 ?_
    rintro _ ⟨s, rfl⟩
    refine le_trans (interp_mono ((isGLB_apt x y f).1 (Set.mem_range_self s))
      ((isGLB_apt x y g).1 (Set.mem_range_self s)) t) ?_
    have e (a : ℝ) : shift x a ⊔ shift y (a-s) = shift (x ⊔ shift y (-s)) a := by
      rw [shift_sup, shift_shift, show -s+a = a-s by ring]
    dsimp only
    rw [e, e, e, vertical _ _ _ ht ht', mix_apply _ _ ht ht']

omit [AptAPI.{0}] in
private theorem ramp_L2 (f : Ramp) : MemLp f 2 (Langlands.displacement x y) := by
  refine ((memLp_displacement x y).norm.add (memLp_const |f 0|)).mono
    f.continuous.aestronglyMeasurable (Filter.Eventually.of_forall fun t => ?_)
  change ‖f t‖ ≤ ‖‖t‖ + |f 0|‖
  rw [Real.norm_of_nonneg (by positivity : 0 ≤ ‖t‖ + |f 0|)]
  exact f.abs_le t

private def excess (f : Ramp) : ℝ :=
  dist (apt x y f) x ^ 2 - ∫ t, (f t)^2 ∂(Langlands.displacement x y)

private theorem energy : RampEnergy (Langlands.displacement x y) (excess x y) where
  zero := by simp [excess, Charted.apt_zero]
  add f a := by
    have e (t : ℝ) : f.add a t ^ 2 = (f t)^2 + (2*a)*(f t) + a^2 := by
      rw [add_apply]; ring
    unfold excess
    rw [apt_add, dist_shift_sq, rk_apt]
    simp_rw [e]
    have h := ramp_L2 x y f
    have h1 := (h.integrable (by norm_num)).const_mul (2*a)
    have h2 : Integrable (fun t => (f t)^2+2*a*f t) (Langlands.displacement x y) :=
      h.integrable_sq.add h1
    rw [integral_add h2 (integrable_const _),
      integral_add h.integrable_sq h1, integral_const_mul, integral_const,
      smul_eq_mul, displacement_univ]
    ring
  scale f s hs hs' := by
    have e (t : ℝ) : mix 0 f s t ^ 2 = s^2 * (f t)^2 := by
      simp [mix_apply _ _ hs hs', mul_pow]
    simp_rw [excess, e]
    rw [straight _ _ _ _ hs hs', apt_zero, dist_interp_left _ _ hs hs', mul_pow,
      dist_comm x, integral_const_mul, ← mul_sub]
  sort f g := by
    unfold excess
    rw [sub_add_sub_comm, sub_add_sub_comm,
      ← integral_add (ramp_L2 x y (f ⊔ g)).integrable_sq (ramp_L2 x y (f ⊓ g)).integrable_sq,
      ← integral_add (ramp_L2 x y f).integrable_sq (ramp_L2 x y g).integrable_sq]
    have e (t) : ((f ⊔ g) t)^2 + ((f ⊓ g) t)^2 = (f t)^2 + (g t)^2 := by
      simp [max_def, min_def]; split <;> ring
    simp_rw [e]
    rw [sub_le_sub_iff_right, apt_sup, apt_inf, add_comm]
    simpa using sort_dist (apt x y f) (apt x y g) x x
  lower {f a} h k := by
    rw [excess, neg_sub]
    refine (sub_le_self _ (sq_nonneg _)).trans ?_
    rw [← smul_eq_mul, ← integral_const]
    exact integral_mono (ramp_L2 x y f).integrable_sq (integrable_const _)
      (fun t => pow_le_pow_left₀ (h t) (k t) _)
  upper {f a} h k := by
    have e (t : ℝ) : f t * (a - f t) = a*f t - (f t)^2 := by ring
    simp_rw [e]
    have hf := ramp_L2 x y f
    rw [integral_sub ((hf.integrable (by norm_num)).const_mul _) hf.integrable_sq,
      integral_const_mul, excess, sub_le_sub_iff_right, dist_comm]
    have h1 := monotone_apt x y h
    have h2 := monotone_apt x y k
    rw [apt_zero] at h1
    rw [apt_const] at h2
    have q := ordered_sq (show 0 ≤ a from (h.trans k) 0) h1 h2
    rwa [rk_apt, add_sub_cancel_left] at q

private theorem speed : dist x y = d₂ x y := by
  obtain ⟨s, hs, upper⟩ := exists_le_translate x y
  obtain ⟨t, ht, w⟩ := exists_le_translate y x
  change y ≤ shift x s at upper
  have lower : shift x (-t) ≤ y :=
    (shift_mono w le_rfl).trans_eq (ext (warm_neg ..))
  let f := (Ramp.id ⊓ Ramp.const s) ⊔ Ramp.const (-t)
  have h : Ramp.const (-t) ≤ f := le_sup_right
  have k : f ≤ Ramp.const s :=
    sup_le inf_le_right (fun _ => (neg_nonpos.mpr ht).trans hs)
  have e : apt x y f = y := by
    dsimp only [f]
    rw [apt_sup, apt_inf, apt_const, apt_const, apt_id,
      inf_eq_left.mpr upper, sup_eq_left.mpr lower]
  have z : (∫ a, f a ^ 2 ∂(Langlands.displacement x y)) = d₂ x y ^ 2 := by
    rw [← integral_sq_displacement]
    apply integral_congr_ae
    filter_upwards [(le_ae_displacement x y).mpr lower, (ae_displacement_le x y).mpr upper]
      with a ha ha'
    change max (min a s) (-t) ^ 2 = _
    rw [min_eq_left ha', max_eq_left ha]
  have q := (energy x y).eq_zero h k
  rw [excess, z, e, dist_comm] at q
  exact (sq_eq_sq₀ dist_nonneg (d₂_nonneg ..)).mp (sub_eq_zero.mp q)

end Em

public theorem emMetricProof [BT.AptAPI.{0}] [EmCoreTheorem] : EmMetricTheorem where
  metric _ _ _ _ := ⟨Em.speed⟩

end OAI.NumberTheory.Langlands.EN
