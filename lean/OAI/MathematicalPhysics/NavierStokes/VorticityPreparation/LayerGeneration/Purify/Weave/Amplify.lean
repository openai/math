module

public import OAI.MathematicalPhysics.NavierStokes.VorticityPreparation.LayerGeneration.Purify.Glass
public import OAI.MathematicalPhysics.NavierStokes.VorticityPreparation.LayerGeneration.Purify.Weave.Vortex
import Mathlib.MeasureTheory.Integral.IntervalIntegral.IntegrationByParts

/-!
# Amplifier gear on envelopes

Each shear has a fast periodic phase. Here we construct the amplifier
trajectory assuming the phase shift of each shear is independently uniform
(an accurate formula because of the post-shear scrub; justified in Deliver).

* `tool`: averaged translation with matrix weight, between washes.
* `tool_near`: good approximation by its frozen action.
* `amplify_leading`: whole gear approximated by leading-action matrix.
  This is identity on low; transfers one transverse component
  into the other on high, by the oscillatory estimate `huedF_mean`.
-/

open OAI.Analysis.AsymptoticField OAI.Analysis.NormEstimates OAI.Analysis.VectorCalculus

namespace OAI.MathematicalPhysics.NavierStokes

@[expose] public noncomputable section
namespace VorticityPreparation.LayerGeneration.Purify.Weave

open Set Metric VortexLayer _root_.MeasureTheory
open scoped FastNormed FastVector ContDiff ComplexConjugate

variable {p : TierBudgets}

/-! ## Averaging facts -/

def uniform : Sampler ℝ := ⟨volume.restrict (Ioc 0 1), fun _ => 1⟩

lemma uniform_good : uniform.Good where
  pos _ := zero_le_one
  mass := by simp [uniform]
  integ hf := by
    simp only [uniform, one_smul]
    exact hf.integrableOn_Icc.mono_set Ioc_subset_Icc_self

lemma uniform_mean {E : Type} [NormedAddCommGroup E] [NormedSpace ℝ E]
    (f : ℝ → E) : uniform.mean f = ∫ x in 0..1, f x := by
  rw [intervalIntegral.integral_of_le zero_le_one]
  simp [Sampler.mean, uniform]

open intervalIntegral

private lemma oscillatory (k a b : ℝ) (hab : |b - a| ≤ 1)
    {u u' : ℝ → ℂ} (hu : ∀ x, HasDerivAt u (u' x) x) (hc : Continuous u')
    {B} (h : ∀ x, ‖u x‖ ≤ B) (h' : ∀ x, ‖u' x‖ ≤ B) :
    ‖∫ x in a..b, u x * cis (k * x)‖ * |k| ≤ 4 * B := by
  have hv x : HasDerivAt (fun x => cis (k * x)) (cis (k * x) * (Complex.I * k)) x := by
    have hk : HasDerivAt (fun x => k * x) k x := by simpa using (hasDerivAt_id' x).const_mul k
    exact (hk.ofReal_comp.const_mul Complex.I).cexp
  have e := integral_mul_deriv_eq_deriv_mul (fun x _ => hu x)
    (fun x _ => hv x) (hc.intervalIntegrable a b) (Continuous.intervalIntegrable
      (by fun_prop) a b)
  simp_rw [← mul_assoc (u _), intervalIntegral.integral_mul_const] at e
  have g : ‖∫ x in a..b, u' x * cis (k * x)‖ ≤ B * |b - a| :=
    norm_integral_le_of_norm_le_const (fun x _ => by rw [norm_mul, norm_cis, mul_one]; exact h' x)
  rw [show |k| = ‖Complex.I * k‖ by simp, ← norm_mul, e]
  pay [h a, h b, norm_cis (k * a), norm_cis (k * b), g, hab]

lemma deriv_periodic {f : ℝ → ℝ} (h : Function.Periodic f 1) :
    Function.Periodic (deriv f) 1 := by
  intro x
  rw [← deriv_comp_add_const, funext h]

/-! ## Oscillatory coefficient -/

lemma stamp_cloth {f : ℝ → ℝ} (h : Stamp p.hard f) :
    Cloth p.hard⁻¹ f p.hard := h.jet

lemma stamp_deriv {f : ℝ → ℝ} (h : Stamp p.hard f) :
    Cloth (p.hard⁻¹ / 4) (deriv f) (4 * p.hard ^ 2) :=
  ((stamp_cloth h).deriv_small (by payfund [])).relax (by payfund [])

lemma periodic_mean {f : ℝ → ℝ} (h : Stamp p.hard f) :
    uniform.mean (fun t => ((deriv f t : ℝ) : ℂ)) = 0 := by
  rw [uniform_mean, integral_eq_sub_of_hasDerivAt
    (fun x _ => ((stamp_cloth h).diff x).hasDerivAt.ofReal_comp)
    (Complex.continuous_ofReal.comp (stamp_deriv h).cont |>.intervalIntegrable _ _),
    show f 1 = f 0 by simpa using h.per 0, sub_self]

def hue (p : TierBudgets) (k t : ℝ) := cis (-k / p.ampFreq * ampG t)

def huedF (p : TierBudgets) (k t : ℝ) := (deriv ampF t : ℝ) * hue p k t

section
variable (st : Stencil p.hard)
include st

lemma continuous_hue (k) : Continuous (hue p k) :=
  continuous_cis.comp (continuous_const.mul (stamp_cloth st.g).cont)

lemma huedF_cont (k) : Continuous (huedF p k) :=
  (Complex.continuous_ofReal.comp (stamp_deriv st.f).cont).mul
    (continuous_hue st _)

private lemma huedF_left (k) : (∫ t in 0..0.5, huedF p k t) = -1 := by
  calc
    _ = ∫ t in 0..0.5, ((deriv ampF t : ℝ) : ℂ) := by
      apply intervalIntegral.integral_congr
      intro t ht
      rw [uIcc_of_le (by norm_num)] at ht
      rw [huedF, hue, st.g_lo ht, mul_zero, cis_zero, mul_one]
    _ = _ := by
      rw [integral_eq_sub_of_hasDerivAt
        (fun t _ => ((stamp_cloth st.f).diff t).hasDerivAt.ofReal_comp)
        ((Complex.continuous_ofReal.comp (stamp_deriv st.f).cont).intervalIntegrable _ _),
        st.f_mid ⟨by norm_num, by norm_num⟩, st.f_left ⟨by norm_num, by norm_num⟩]
      simp

omit st in
private lemma flat {f : ℝ → ℝ} {a b c : ℝ}
    (h : ∀ z ∈ Icc a b, f z = c) (x) (hx : a < x) (hx' : x < b) :
    deriv f x = 0 := by
  have he : f =ᶠ[nhds x] (fun _ => c) :=
    Filter.eventuallyEq_of_mem (Icc_mem_nhds hx hx') h
  rw [he.deriv_eq, deriv_const]

private lemma huedF_right (k) :
    (∫ t in 0.5..1, huedF p k t) =
      ∫ t in 0.5..1, (deriv ampF t : ℝ) * cis (-k / p.ampFreq * t) := by
  apply integral_congr_uIoo
  rw [uIoo_of_lt (by norm_num)]
  rintro x ⟨hx, hx'⟩
  dsimp only
  rw [huedF]
  obtain hl | hl := lt_or_ge x 0.55
  · rw [flat (fun _ hz => st.f_mid hz) x (lt_trans (by norm_num) hx) (hl.trans (by norm_num)),
      Complex.ofReal_zero, zero_mul, zero_mul]
  obtain hr | hr := lt_or_ge 0.85 x
  · rw [flat (fun _ hz => st.f_right hz) x (lt_trans (by norm_num) hr) hx',
      Complex.ofReal_zero, zero_mul, zero_mul]
  rw [hue, st.g_hi ⟨hl, hr⟩]

lemma huedF_mean {k} (hk : Snapped p k) (hne : k ≠ 0) :
    ‖uniform.mean (huedF p k) + 1‖ ≤ p.κ ^ (-0.5 : ℝ) := by
  have hi := (huedF_cont st k).intervalIntegrable (μ := volume)
  rw [uniform_mean, ← integral_add_adjacent_intervals (hi 0 0.5) (hi 0.5 1),
    huedF_left st, add_comm (-1), add_assoc, neg_add_cancel, add_zero, huedF_right st]
  have h := stamp_deriv st.f
  have h' := h.deriv_small (by payfund [])
  have g := oscillatory (-k / p.ampFreq) 0.5 1 (by norm_num)
    (u := fun t => ((deriv ampF t : ℝ) : ℂ))
    (fun x => (h.diff x).hasDerivAt.ofReal_comp)
    (Complex.continuous_ofReal.comp h'.cont) (B := p.tierBudget 1)
    (fun x => by payfund [h.value x]) (fun x => by payfund [h'.value x])
  payfund [g, hk.lo hne, abs_div (-k) p.ampFreq, abs_neg k]

end

/-! ## Shear coefficient and jump -/

class Taut (a : Setting p) : Prop where
  legal : LegalPath a
  plates : Plates a p.hard

@[scoped trop_rule]
lemma gain_range (a : Setting p) [Taut a] :
    Tropical.Trop.Trigger a.A (p.κ ^ (0.1 : ℝ) ≤ a.A ∧ a.A ≤ p.κ ^ (0.2 : ℝ)) :=
  Tuned.gain Taut.legal

/-- Forward displacement in a shear. -/
def kickShift (a : Setting p) (o : Bool) (t : ℝ) : R3 :=
  (ampG t / p.ampFreq) • unitVec 0 + (a.A / p.ampFreq * ampF t) • unitVec (rx o)

lemma kick_first (a : Setting p) (o t) :
    kickShift a o t 0 = ampG t / p.ampFreq := by
  have h : 0 ≠ rx o := by cases o <;> decide
  simp [kickShift, h]

lemma kick_wave (a : Setting p) (o t k) : wave k (-kickShift a o t) = hue p k t := by
  change cis (k * -kickShift a o t 0) = _
  rw [kick_first, hue]
  congr 1; ring

def mild (o : Bool) (t : ℝ) : Matrix3 :=
  1 - ((deriv ampG t : ℝ) : ℂ) • elementary (tx o) 0

/-- Impulse matrix, without phase factor. -/
def plate (a : Setting p) (o : Bool) (t : ℝ) : Matrix3 :=
  mild o t - ((deriv ampF t : ℝ) : ℂ) • (a.A : ℂ) • elementary (tx o) (rx o)

/-- Normalization to account for gain in a high-frequency transmission. -/
def boost (a : Setting p) (k : ℝ) := if k = 0 then 1 else a.A⁻¹

/-- Weight in shear average: normalization × phase × impulse matrix. -/
def flash (a : Setting p) (k : ℝ) (o : Bool) (t : ℝ) : Matrix3 :=
  (boost a k * hue p k t) • plate a o t

lemma elementary_bar (i j v) : elementary i j (bar v) = bar (elementary i j v) := by
  rw [elementary_apply, elementary_apply, bar_smul, bar_unitVec]
  rfl

lemma plate_bar (a : Setting p) (o t v) : plate a o t (bar v) = bar (plate a o t v) := by
  simp only [plate, mild, sub_apply, smul_apply,
    one_apply_eq_self, map_sub, bar_smul, elementary_bar, Complex.conj_ofReal]

lemma flash_bar (a : Setting p) (k o t v) :
    flash a (-k) o t (bar v) = bar (flash a k o t v) := by
  rw [flash, flash, smul_apply, smul_apply,
    plate_bar, bar_smul, map_mul, Complex.conj_ofReal]
  rw [hue, hue, neg_div, neg_mul, cis_neg]
  simp only [boost, neg_eq_zero]

lemma plate_first (a : Setting p) (o t v) : plate a o t v 0 = v 0 := by
  have h : 0 ≠ tx o := by cases o <;> decide
  simp [plate, mild, h]

lemma flash_transverse (a : Setting p) (k o t v) (h : v 0 = 0) :
    flash a k o t v 0 = 0 := by
  change _ * plate a o t v 0 = 0
  rw [plate_first, h, mul_zero]

lemma stencil (a : Setting p) [Taut a] : Stencil p.hard :=
  (Taut.plates (a := a)).toStencil

variable (a : Setting p) [Taut a]

@[fun_prop]
lemma continuous_kickShift (o) : Continuous (kickShift a o) := by
  have hf := (stamp_cloth (stencil a).f).cont
  have hg := (stamp_cloth (stencil a).g).cont
  unfold kickShift; fun_prop

lemma kickShift_periodic (o) : Function.Periodic (kickShift a o) 1 := by
  intro t
  rw [kickShift, (stencil a).g.per, (stencil a).f.per]; rfl

lemma shift_size (o t) : ‖kickShift a o t‖ ≤ p.κ ^ (-1.5 : ℝ) := by
  rw [kickShift]
  payfund [(stamp_cloth (stencil a).f).value t, (stamp_cloth (stencil a).g).value t,
    norm_unitVec (𝕜 := ℝ) (d := 3) 0, norm_unitVec (𝕜 := ℝ) (rx o)]

lemma mild_size (st : Stencil p.hard) (o t) : ‖mild o t‖ ≤ p.hard ^ 10 := by
  rw [mild]
  refine (norm_sub_le ..).trans ?_
  rw [norm_smul]
  payfund [(stamp_deriv st.g).value t, norm_el (𝕜 := ℂ) (tx o) 0]

lemma plate_size (o t) : ‖plate a o t‖ ≤ p.κ ^ (0.21 : ℝ) := by
  rw [plate]
  refine (norm_sub_le ..).trans ?_
  rw [norm_smul, norm_smul]
  payfund [mild_size (stencil a) o t, (stamp_deriv (stencil a).f).value t,
    norm_el (𝕜 := ℂ) (tx o) (rx o)]

lemma boost_bound (k) : |boost a k| ≤ 1 := by
  unfold boost
  split
  · simp
  rw [abs_inv, abs_of_pos (by payfund [])]
  payfund []

lemma norm_hue (k t) : ‖hue p k t‖ = 1 := norm_cis _

lemma flash_size (k o t) : ‖flash a k o t‖ ≤ p.κ ^ (0.21 : ℝ) := by
  rw [flash, norm_smul]
  pay [norm_hue (p := p) k t, plate_size a o t, boost_bound a k]

@[fun_prop]
lemma continuous_plate (o) : Continuous (plate a o) := by
  have hf := (stamp_deriv (stencil a).f).cont
  have hg := (stamp_deriv (stencil a).g).cont
  unfold plate mild
  fun_prop

@[fun_prop]
lemma continuous_flash (k o) : Continuous (flash a k o) := by
  have hc := continuous_hue (stencil a) k
  unfold flash
  fun_prop

lemma plate_periodic (o) : Function.Periodic (plate a o) 1 := by
  intro t
  rw [plate, mild, deriv_periodic (stencil a).f.per, deriv_periodic (stencil a).g.per]; rfl

/-! ## Frozen calculation -/

lemma uniform_smul_const {E : Type} [NormedAddCommGroup E] [NormedSpace ℝ E]
    [NormedSpace ℂ E] [CompleteSpace E] (v : E) {f : ℝ → ℂ} (hf : Continuous f) :
    uniform.mean (fun t => f t • v) = uniform.mean f • v :=
  uniform_good.map ((ContinuousLinearMap.toSpanSingleton ℂ v).restrictScalars ℝ) hf

omit [Taut a] in
lemma flash_zero (o t) : flash a 0 o t = plate a o t := by
  simp [flash, boost, hue]

lemma direct (o) : uniform.mean (flash a 0 o) = 1 := by
  rw [funext (flash_zero a o)]
  have hf : Continuous (fun t => ((deriv ampF t : ℝ) : ℂ)) :=
    Complex.continuous_ofReal.comp (stamp_deriv (stencil a).f).cont
  have hg : Continuous (fun t => ((deriv ampG t : ℝ) : ℂ)) :=
    Complex.continuous_ofReal.comp (stamp_deriv (stencil a).g).cont
  unfold plate mild
  rw [uniform_good.sub (by fun_prop) (by fun_prop),
    uniform_good.sub continuous_const (by fun_prop),
    uniform_good.const, uniform_smul_const _ hf, uniform_smul_const _ hg,
    periodic_mean (stencil a).f, periodic_mean (stencil a).g, zero_smul, zero_smul,
    sub_zero, sub_zero]

lemma flash_error {k} (hne : k ≠ 0) (o t) :
    ‖flash a k o t + huedF p k t • elementary (tx o) (rx o)‖ ≤ p.κ ^ (-0.05 : ℝ) := by
  have e :
      (boost a k * hue p k t) * (((deriv ampF t : ℝ) : ℂ) * a.A) = huedF p k t := by
    have ha : (a.A : ℂ) ≠ 0 := Complex.ofReal_ne_zero.mpr (by payfund [])
    rw [boost, ite_eq_right hne, Complex.ofReal_inv, huedF]
    field_simp
  rw [flash, plate, smul_sub, ← mul_smul ((deriv ampF t : ℝ) : ℂ),
    ← mul_smul, e, sub_add_cancel, boost, ite_eq_right hne, norm_smul]
  payfund [mild_size (stencil a) o t, norm_hue (p := p) k t]

lemma flash_mean {k} (hk : Snapped p k) (hne : k ≠ 0) (o) :
    ‖uniform.mean (flash a k o) - elementary (tx o) (rx o)‖ ≤ p.κ ^ (-0.04 : ℝ) := by
  let M : Matrix3 := elementary (tx o) (rx o)
  have err : ‖uniform.mean (flash a k o) + uniform.mean (huedF p k) • M‖ ≤
      p.κ ^ (-0.05 : ℝ) := by
    have hc := huedF_cont (stencil a) k
    have hd : Continuous (fun t => huedF p k t • M) := hc.smul continuous_const
    rw [← uniform_smul_const M hc, ← uniform_good.add (continuous_flash a _ _) hd]
    exact uniform_good.norm (fun t _ => flash_error a hne o t)
  rw [show (elementary (tx o) (rx o) : Matrix3) =
      (uniform.mean (huedF p k) + 1) • M - uniform.mean (huedF p k) • M by
    rw [add_smul, one_smul, add_sub_cancel_left]]
  rw [sub_sub_eq_add_sub]
  refine (norm_sub_le ..).trans ((add_le_add err le_rfl).trans ?_)
  rw [norm_smul]
  payfund [huedF_mean (stencil a) hk hne, norm_el (𝕜 := ℂ) (tx o) (rx o)]

/-! ## Gear rule -/

def tool (f : Frame) (k : ℝ) (o : Bool) :=
  uniform.conv (flash a k o) (fun t => f.matrix (-kickShift a o t))

def amplify (f : Frame) (k : ℝ) (o : Bool) :=
  (wash p f k).comp ((tool a f k o).comp (wash p f k))

def liftMatrix (k : ℝ) (o : Bool) : Matrix3 :=
  if k = 0 then 1 else elementary (tx o) (rx o)

lemma lift_bound (k o) : ‖liftMatrix k o‖ ≤ 1 := by
  rw [liftMatrix]; split
  · exact norm_one.le
  exact norm_el ..

lemma tool_actual (f k o) {F} (hF : Differentiable ℝ F) (x) :
    (tool a f k o).run F x = uniform.mean
      (fun t => flash a k o t (F (x + f.matrix (-kickShift a o t)))) :=
  uniform_good.conv_actual (continuous_flash a k o) (by fun_prop) hF _

lemma amplify_mirror (f k o) :
    Mirrors (amplify a f k o) (amplify a f (-k) o) := by
  have h := mist_mirror (p := p) f k false
  exact h.comp ((uniform_good.mirrors (continuous_flash a _ _) (by fun_prop)
    (continuous_flash a _ _) (flash_bar a k o)).comp h)

lemma tool_near (f k o) (s : Scale p) (low : Prop) :
    Near s low (tool a f k o) 1 (tool a f k o).matrix (p.mist * s.price) := by
  apply uniform_good.near (continuous_flash a _ _) (by fun_prop) _
    (fun _ z => flash_transverse a _ _ z)
  · intro t _
    payfund [shift_size a o t, f.norm_matrix]
  · payfund []
  intro t _
  payfund [shift_size a o t, f.norm_matrix, flash_size a k o t]

lemma tool_close (f) {k} (hk : Snapped p k) (o) :
    ‖(tool a f k o).matrix - liftMatrix k o‖ ≤ p.κ ^ (-0.04 : ℝ) := by
  change ‖uniform.mean _ - _‖ ≤ _
  rw [liftMatrix]
  by_cases h : k = 0
  · rw [ite_eq_left h, h, direct, sub_self, norm_zero]
    payfund []
  rw [ite_eq_right h]
  exact flash_mean a hk h _

lemma tool_bound (f) {k} (hk : Snapped p k) (o) : ‖(tool a f k o).matrix‖ ≤ 2 := by
  rw [← sub_add_cancel (tool a f k o).matrix (liftMatrix k o)]
  payfund [tool_close a f hk o, lift_bound k o]

lemma amplify_near (f) {k} (hk : Snapped p k) (o) (s : Scale p) (low : Prop) :
    Near s low (amplify a f k o) 3 (amplify a f k o).matrix
      (65536 * p.mist * s.price) := by
  have h := mist_near f s low k false
  rw [show (3 : ℝ) = 1 + 1 + 1 by norm_num]
  apply (h.comp ((tool_near a f k o s low).comp h)).relax
  payfund [mist_bound (p := p) f k false, tool_bound a f hk o]

lemma amplify_leading (f) {k} (hk : Snapped p k) (o) (s : Scale p) (low : Prop) :
    Near s low (amplify a f k o) 3 (liftMatrix k o) (p.κ ^ (-0.0007 : ℝ)) := by
  have h := (mist_near f s low k false).switch 1
  have g := h.comp (((tool_near a f k o s low).switch (liftMatrix k o)).comp h)
  rw [one_mul, mul_one] at g
  norm_num only at g
  apply g.relax
  payfund [mist_close f hk false, tool_close a f hk o, lift_bound k o]

end VorticityPreparation.LayerGeneration.Purify.Weave

end

end OAI.MathematicalPhysics.NavierStokes
