module

public import OAI.MathematicalPhysics.VacuumCollapse.SmoothBranching.ADS.Wave.WStable.Ticket
public import OAI.MathematicalPhysics.VacuumCollapse.SmoothBranching.ADS.Collar.CommonEmptyGeoShiftAPI

/-!
# Jacobi approximations in lab windows

For now all spacetime metrics here are in the future convention; `s`
is future center. We use a `Postcard` at the center (local wave,
detune and alignment gauge). This gives an approximating metric
(`day`) together with Jacobi approximations (`beam`) in the whole
window.

* `Typhon`: centered time scaling and rotation (`wind`). Changing
  center just applies a time shift and a constant rotation. Pulling
  a free metric representative, this has first-order effect
  `Tune.cardLie` (cf. `gust`).
* Estimates on the periodic waves of the vacuum expansion.
* Approximate Jacobi solution: `Safe.mark`. Take the polynomial
  solution, pull it by the centered screw and then by the alignment
  lens.
* Coherence (`Safe.coherent`): upon changing center the Jacobi
  column hasn't changed, modulo high-order errors and a correction
  free field. Correction has generator
  `J` times `Meter.motor` (in the past-time convention), on input
  band with no frequency leakage. Indeed there are two terms:
  shift effect as above, and the mixed secular coefficient from
  changing the center in the secular wave.

See ADS packet lift and windowed delay computations; `Focus` for
the precise requirements in the application.
-/

namespace OAI.MathematicalPhysics.VacuumCollapse.SmoothBranching.ADS.Wave.WStable

set_option autoImplicit false
set_option genSizeOf false
set_option genInjectivity false

@[expose] public section
noncomputable section

open scoped Extensions.Matrix RealArith
open Ultra ZoomCalc Filter
open scoped FastInstances FastInstances.Normed FastInstances.Elementwise FastInstances.Euclidean
open scoped ContDiff Topology Matrix Matrix.Norms.Elementwise Real
sb_fix_matrix

namespace Typhon
open SmoothBranching.Extensions
open Collar ADS.Cal

/-! ### The rotation as an exponential -/

variable [ShiftAPI]

def apply3 : Mat 3 3 →L[ℝ] V 3 →L[ℝ] V 3 :=
  LinearMap.toContinuousLinearMap
    (LinearMap.toContinuousLinearMap.toLinearMap.comp (Matrix.mulVecBilin ℝ ℝ))

lemma rotation_exp (w : V 3) (t : ℝ) :
    rotation w t = S3.rotate (S3.exp ((t/2) • w)) := by
  suffices h : ∀ u : S2, rotation w t *ᵥ u.1 = S3.rotate (S3.exp ((t/2) • w)) *ᵥ u.1 from
    Matrix.ext_of_mulVec_single (fun i => h ⟨Pi.single i 1, by simp⟩)
  intro u
  let v (s : ℝ) := S3.rotate (S3.exp ((s/2) • w)) *ᵥ u.1
  let C := Hyp.crossMat w
  have h (s) : HasDerivAt (fun r => rotation w (-r) *ᵥ v r) 0 s := by
    have hs := nice_rotation w (-s)
    have g := (niceAtM_real.mp hs).differentiableAt.hasDerivAt
    rw [← dotM_real hs, dot_rotation, ← rotation_cross] at g
    have e := apply3.hasFDerivAt.comp_hasDerivAt s (g.scomp s (hasDerivAt_id' s).neg)
    have d : HasDerivAt v (C *ᵥ v s) s := by
      rw [cross_mulVec]; exact S2.hasDerivAt_spin_half ..
    rw [neg_one_smul] at e
    refine (e.clm_apply d).congr_deriv ?_
    change (-(rotation w (-s) * C)) *ᵥ _ + rotation w (-s) *ᵥ C *ᵥ v s = 0
    rw [Matrix.neg_mulVec, ← Matrix.mulVec_mulVec, neg_add_cancel]
  have g := is_const_of_deriv_eq_zero (fun s => (h s).differentiableAt) (fun s => (h s).deriv) t 0
  simp only [neg_zero, rotation_zero, Matrix.one_mulVec,
    v, zero_div, zero_smul, S3.exp_zero, S3.rotate_one] at g
  exact (congrArg (rotation w t *ᵥ ·) g.symm).trans (by
    rw [Matrix.mulVec_mulVec, ← rotation_add, add_neg_cancel, rotation_zero, Matrix.one_mulVec])

/-- Displacement as a smooth function of space and of two shift parameters. -/
def step (p : V 3 × ℝ × V 3) : V 4 :=
  tx p.2.1 (rotation p.2.2 1 *ᵥ p.1 - p.1)

lemma step_zero (x) : step (x, 0) = 0 := by
  simp [step, rotation_zero_axis]

omit [ShiftAPI] in
lemma smooth_rotate : ContDiff ℝ ∞ (S3.rotate ∘ S3.exp) :=
  cm_flat_iff.mp (S3.cm_rotate.comp S3.cd_exp)

lemma smooth_rotation : ContDiff ℝ ∞ (fun w : V 3 => rotation w 1) := by
  simp only [rotation_exp]
  exact smooth_rotate.comp ((contDiff_const (c:=(1:ℝ)/2)).smul contDiff_id)

lemma smooth_step : ContDiff ℝ ∞ step := by
  have h := smooth_rotation
  exact (contDiff_fst.comp contDiff_snd).tx (((apply3.contDiff.comp
    (h.comp (contDiff_snd.comp contDiff_snd))).clm_apply
      contDiff_fst).sub contDiff_fst)

/-! ### Centered screw -/

variable (d : ℝ) (w : V 3)

def shift (t : ℝ) : Brush := fun x => x + tx t 0

def wind (s : ℝ) : Brush := shift s ∘ screw d w ∘ shift (-s)

omit [ShiftAPI] in
lemma shift_sp (t x) : sp (shift t x) = sp x := by simp [shift, sp_add]

omit [ShiftAPI] in
lemma wind_eq (s x) :
    wind d w s x = tx (x 0 + (x 0-s) * d) (rotation w (-(x 0-s)) *ᵥ sp x) := by
  change tx _ (_ *ᵥ sp (shift (-s) x)) + tx s 0 = _
  have e : shift (-s) x 0 = x 0 - s := rfl
  rw [← tx_add, add_zero, e, shift_sp]
  congr 1
  ring

omit [ShiftAPI] in
lemma smooth_shift (s) : ContDiff ℝ ∞ (shift s) :=
  contDiff_id.add contDiff_const

lemma smooth_screw : ContDiff ℝ ∞ (screw d w) :=
  contDiff_iff_contDiffAt.mpr fun x =>
    ((niceV_real.mp (nice_screw d w x))).self_of_nhds

lemma smooth_wind (s) : ContDiff ℝ ∞ (wind d w s) :=
  (smooth_shift _).comp ((smooth_screw ..).comp (smooth_shift _))

lemma z_wind (s x) : defZ (wind d w s x) = defZ x := by
  have e t y : defZ (shift t y) = defZ y := by rw [defZ, shift_sp]; rfl
  rw [wind, Function.comp_apply, e, Function.comp_apply]
  exact (z_screw ..).trans (e ..)

omit [ShiftAPI] in
lemma ice_wind (s x) : wind d w s (ice x) = ice (wind d w s x) := by
  rw [← tx_sp x, ice_tx, wind_eq, wind_eq]
  simp only [sp_tx, tx_zero, Matrix.mulVec_neg, ice_tx]

lemma wind_sub (s x) :
    wind d w s x - x = step (sp x, (x 0-s)*d, (x 0-s) • (-w)) := by
  rw [← tx_sp x, wind_eq, ← tx_sub]
  simp only [sp_tx, tx_zero, step, add_sub_cancel_left, smul_neg, ← neg_smul, rotation_smul, mul_one]

omit [ShiftAPI] in
lemma tug_twice {φ ψ : Brush} (hf : ContDiff ℝ ∞ φ) (hg : ContDiff ℝ ∞ ψ) (h) :
    tug (ψ ∘ φ) 1 h = tug φ 1 (tug ψ 1 h) := by
  rw [tug_comp (hf.differentiable (by simp)) (hg.differentiable (by simp)), one_mul]; rfl

omit [ShiftAPI] in
lemma tug_shift (s h) : tug (shift s) 1 h = h ∘ shift s :=
  tug_add_right ..

lemma tug_screw : tug (screw d w) 1 bg = Collar.shift d w := by
  funext x
  rw [tug_one, ← Ext.EE.Spot.Jac_real (nice_screw d w x)]
  exact pull_screw ..

lemma tug_wind (s) : tug (wind d w s) 1 bg = Collar.shift d w := by
  have b : tug (shift s) 1 bg = bg := by
    funext x; rw [tug_shift, Function.comp_apply, bg, shift_sp]; rfl
  rw [wind, tug_twice ((smooth_screw ..).comp (smooth_shift _)) (smooth_shift _), b,
    tug_twice (smooth_shift _) (smooth_screw ..), tug_screw, tug_shift]
  funext x
  rw [Function.comp_apply, Collar.shift]
  simp only [Collar.g, show tail (shift (-s) x) = tail x from shift_sp ..]; rfl

/-! ### Changing center -/

omit [ShiftAPI] in
lemma shift_tx (s t x) : shift s (tx t x) = tx (t+s) x := by
  rw [shift, ← tx_add, add_zero]

def turn (t : ℝ) : Brush := (border (rotation w t)).mulVec

omit [ShiftAPI] in
lemma smooth_turn (t) : ContDiff ℝ ∞ (turn w t) :=
  (LinearMap.toContinuousLinearMap (border (rotation w t)).mulVecLin).contDiff

omit [ShiftAPI] in
lemma turn_tx (s t x) :
    turn w s (tx t x) = tx t (rotation w s *ᵥ x) := by
  simpa only [one_mul, zero_dotProduct, add_zero, smul_zero, zero_add] using!
    block_mulVec 1 0 0 (rotation w s) t x

lemma change_center (s t) :
    wind d w s = (turn w (s-t) ∘ shift (-(s-t)*d)) ∘ wind d w t := by
  funext x
  rw [Function.comp_apply, Function.comp_apply, wind_eq, wind_eq, shift_tx, turn_tx,
    Matrix.mulVec_mulVec, ← rotation_add, show s-t + -(x 0-t) = -(x 0-s) by ring]
  congr 1
  ring

variable [Request] [Design] [Moment] [OscAPI] [SchAPI]
variable [TT.Theory] [SecMetric] [SecNorm] [Ward.MetricTheory]
open Trine Tune Ward

omit [ShiftAPI] in
lemma solo_advance (t v) :
    solo (advance t v) = tug (shift t) 1 (solo v) := by
  funext x
  rw [solo_data, solo_data,
    ← MetricTheory.time1 (data_state _) (data_state _) (stepT_data t v), tug_shift,
    Function.comp_apply, ← tx_sp x, shift_tx]; rfl

omit [SchAPI] in
lemma solo_orbit (v t) :
    solo (orbit w v t) = tug (turn w t) 1 (solo v) := by
  have ho : StepO (rotation w t) (data v) (data (orbit w v t)) := by
    rw [rotation_exp, div_eq_mul_inv, mul_smul]
    intro u i j
    exact wall_swivel _ _ u
  funext x
  rw [solo_data, solo_data,
    ← MetricTheory.rotate1 (data_state _) (data_state _) (rotation_orth ..) ho,
    tug_one, turn, jac_matrix]
  exact re_pullBoth ..

def gust (v : Tune) (t : ℝ) := advance (-t*d) (orbit w v t)

theorem solo_wind (v s t) :
    tug (wind d w s) 1 (solo v) = tug (wind d w t) 1 (solo (gust d w v (s-t))) := by
  rw [change_center d w s t,
    tug_twice (smooth_wind ..) ((smooth_turn ..).comp (smooth_shift _)),
    tug_twice (smooth_shift _) (smooth_turn ..), gust, solo_advance, solo_orbit]

end Typhon

/-! ### The infinitesimal shift -/

namespace Typhon
open Tune

variable [Request] [Design] [Moment]
variable (d : ℝ) (w : V 3) (v : Tune)

open ADS.Tree (cis)

lemma gust_zero : gust d w v 0 = v := by
  rw [gust, neg_zero, zero_mul, orbit_zero]
  ext i
  change cis (_ * 0) * _ = _
  rw [mul_zero, Tree.cis_zero, one_mul]

lemma deriv_gust (t : ℝ) :
    HasDerivAt (gust d w v) (cardLie d w (gust d w v t)) t := by
  have e := cardLie_add d 0 0 w
  rw [add_zero, zero_add] at e
  rw [e, add_apply, gust, advance, cardLie_diag 0 w _ (by
    intro i j h; rw [h])]
  let L := PiLp.continuousLinearEquiv 2 ℝ (fun _ : Cal => ℂ)
  have h := hasDerivAt_pi.mp (L.hasFDerivAt.comp_hasDerivAt t (orbit_hasDerivAt w v t))
  suffices ∀ (f : ℝ → Tune) (u), (∀ i, HasDerivAt (fun s => (f s) i) (u i) t) → HasDerivAt f u t by
    refine this _ _ (fun i => ?_)
    have a := (Tree.hasDerivAt_cis _).scomp t
      (((hasDerivAt_id' t).neg.mul_const d).const_mul (i.freq : ℝ))
    refine (a.mul (h i)).congr_deriv ?_
    rw [PiLp.add_apply, cardLie_time]
    congr 1
    change (_ : ℝ) • (cis (i.freq * (-t*d)) * _) * orbit w v t i =
      _ * (cis (i.freq * (-t*d)) * orbit w v t i)
    rw [Complex.real_smul]; push_cast; ring
  intro f u k
  exact L.symm.hasFDerivAt.comp_hasDerivAt t (hasDerivAt_pi.mpr k)

lemma norm_gust [CombTheory] (t) : ‖gust d w v t‖ = ‖v‖ := by
  refine Eq.trans ?_ (norm_orbit w v t)
  simp only [gust, advance, EuclideanSpace.norm_eq, diag_apply,
    norm_mul, Tree.norm_cis, one_mul]

end Typhon

section
variable [Zoom]

lemma RPrice.path {E : Hy Type} [∀ [UIdx], NormedAddCommGroup E] [∀ [UIdx], NormedSpace ℝ E]
    {f g : ∀ [UIdx], ℝ → E} {t : Hy ℝ} {p q : ℝ} (ht : RPrice q t)
    (hd : Ev (∀ s, HasDerivAt f (g s) s))
    (hb : ∀ s : Hy ℝ, RPrice q s → RPrice p (g s)) :
    RPrice (p+q) (f t - f 0) := by
  obtain ⟨C, hC, _, h⟩ := thin.uniform (fun s => s ∈ Set.Icc (-|t|) |t|) (fun s => ‖g s‖)
    (fun _ => stepR p) (fun s hs => hb s (ht.norm.of_le_real (hs.mono fun h => abs_le.mpr h)))
  have hc : RPrice p (C * stepR p) := by
    have h : RPrice 0 C := by simpa [RPrice] using (thin.bound_one.mpr hC).abs
    simpa only [zero_add] using h.mul (.step p)
  apply (hc.mul ht.norm).of_le_real
  filter_upwards [h, hd] with _ h hd
  simp only [abs_norm, abs_of_pos (stepR_pos _)] at h
  simpa only [sub_zero] using! (convex_Icc ..).norm_image_sub_le_of_norm_hasDerivWithin_le
    (fun s _ => (hd s).hasDerivWithinAt) h
    (abs_le.mp (show |0| ≤ |t| by rw [abs_zero]; exact abs_nonneg _))
    (abs_le.mp (le_refl |t|))
variable {s t : Hy ℝ}

lemma RPrice.revGap {r} (h : RPrice r (s-t)) : RPrice r (t-s) :=
  h.neg.congr (.of_forall (neg_sub ..))

end

lemma flip_ice (y) : WGeo.Yard.flip y = ice y := by
  rw [← tx_sp y, ice_tx]; rfl

lemma tug_reflector (g) : tug ice 1 g = reflector g := by
  funext y; rw [tug_ice, reflector_apply, flip_ice]

abbrev RepMap := Rep →ₗ[ℝ] Rep

def tugMap (φ : Brush) (a : V 4 → ℝ) : RepMap where
  toFun := tug φ a
  map_add' _ _ := tug_add ..
  map_smul' _ _ := tug_smul ..

-- Internal proofs from here on grouped in block context by stage,
-- taking a common set of contract assumptions at each stage.

open scoped CanvasNotation
set_option linter.unusedSectionVars false
variable [Request] [Design] [Block]

section
/-! ### Spindle estimates -/
open Typhon Tune
variable [OptNorm]

def Spindle.wind [UIdx] (m : Spindle) (s : ℝ) := Typhon.wind m.clock m.axis s

def Spindle.gust [UIdx] (m : Spindle) := Typhon.gust m.clock m.axis

def Spindle.whirl [UIdx] (m : Spindle) : Op := cardLie m.clock m.axis

namespace Quiet
variable {m : Hy Spindle} (h : Quiet m)
include h

lemma price_clock : RPrice (Pₘ + -Fₘ) m.clock := price_flick.mul h.clock

lemma price_axis : RPrice (Pₘ + -Fₘ) m.axis := price_flick.smul h.axis

section
variable [CombTheory]
variable {x : BTune} {p : ℝ} {t : Hy ℝ}

lemma price_whirl (hx : RPrice p x) : RPrice (p+0.999*Pₘ) (m.whirl x) :=
  (hx.lie h.price_clock h.price_axis).mono (by price [height_small])

lemma drift (hx : RPrice 0 x) (ht : RPrice (-4) t) :
    RPrice (0.998*Pₘ) (m.gust x t - x) :=
  ((ht.path (.of_forall (deriv_gust m.clock m.axis x)) (fun _ _ =>
    h.price_whirl (hx.norm.of_le_real (.of_forall (norm_gust ..).le)))).congr
      (.of_forall (by intro; rw [gust_zero]; rfl))).mono (by price [])

lemma remainder (hx : RPrice 0 x) (ht : RPrice (-4) t) :
    RPrice (1.99*Pₘ) (m.gust x t - x - t • m.whirl x) := by
  have hd : Ev (∀ t, HasDerivAt (fun s => m.gust x s - s • m.whirl x)
      (m.whirl (m.gust x t - x)) t) := .of_forall fun s => by
    rw [map_sub]
    simpa only [one_smul] using! (deriv_gust m.clock m.axis x s).sub
      ((hasDerivAt_id' s).smul_const (m.whirl x))
  have hm := ht.path hd (fun _ hs => h.price_whirl (h.drift hx hs))
  exact (hm.mono (by price [])).congr (.of_forall (by
    intro; rw [sub_right_comm, zero_smul, sub_zero]
    simp only [Spindle.gust, gust_zero]))

end

variable [Collar.ShiftAPI] {s : Hy ℝ}

lemma fleck : Fleck s Uₘ (0.999*Pₘ) (m.wind s) 1 where
  width := width_pos.le
  gap := by price []
  gain := by simp only [sub_self]; exact .zero
  maps hx := hx.1.mono fun hx => by rwa [Spindle.wind, z_wind]
  drift := by
    have ht := Mist.time (s := s) width_pos.le
    have ha := (ht.smul (.const h.price_clock)).pair (ht.smul (.const h.price_axis.neg))
    have hstep := Stable.disk (s := s) width_pos.le (fun _ =>
      .of_forall fun _ => smooth_step.contDiffAt)
    exact ((hstep.gap width_pos.le ha.base (by price [])).mono (by price [])).eq
      (.of_forall (funext fun x => by
        rw [step_zero, sub_zero, Pi.sub_apply, Spindle.wind, id_eq, wind_sub]
        rfl))

lemma gap [Collar.Theory] : Mist s Uₘ (0.998*Pₘ) (m.base - bg) :=
  ((h.fleck.pull_err (Still.background.mist width_pos.le)).mono (by price [])).eq
    (.of_forall (by intro; rw [Spindle.wind, tug_wind]; rfl))

end Quiet

end

/-!
## Pricing the waves
-/

section
open Tune Trine Ward
variable [OscAPI] [SchAPI]
variable {s t : Hy ℝ} {p q r : ℝ} {x y z : BTune}

namespace RPrice

lemma face (hx : RPrice p x) : RPrice p (re x) :=
  hx.norm.of_le_real (.of_forall (norm_re_le _))

lemma core_power (hx : RPrice p x) (n : ℕ) :
    RPrice (p - (n+14:ℝ)*height) (power n (core x)) := by
  obtain ⟨C, _, h⟩ := spn_data n
  refine (((RPrice.const C).mul ((price_mid.pow (n+14)).mul hx.face.norm)).of_le_real
    (.of_forall ?_)).mono (by push_cast; rarith)
  intro
  rw [Real.norm_of_nonneg (by unfold power; positivity)]
  exact h mid_pos.le (cut_all_mid _)

private lemma tall (n : ℕ) :
    0 ≤ n * height ∧ n * (10^100 * height) ≤ n * Pₘ ∧ 0 ≤ n * Pₘ :=
  ⟨mul_nonneg (Nat.cast_nonneg _) height_pos.le,
    mul_le_mul_of_nonneg_left height_small.le (Nat.cast_nonneg _),
    mul_nonneg (Nat.cast_nonneg _) (by price [])⟩

lemma lost (hx : RPrice p x) (n : ℕ) :
    RPrice (p - Uₘ/10-n*Uₘ/10) (power (loss n) (core x)) :=
  (hx.core_power _).mono (by
    rw [loss_spec]
    obtain ⟨a, b, c⟩ := tall n
    rarith [a, b, c, height_pos, height_small])

variable [SecMetric] [SecNorm] [MetricTheory]

open Ward.MetricTheory

lemma climb_back (hx : RPrice p x) (hy : RPrice q y) (hz : RPrice r z) (n : ℕ) :
    RPrice (p+q+r - Uₘ/10-n*Uₘ/10) (power (loss n) (climb x y z)) := by
  obtain ⟨C, _, h⟩ := estimate4 (loss n)
  refine ((((const C).mul (hx.core_power _)).mul (hy.core_power _)).mul
    (hz.core_power _)).of_le_real (.of_forall (fun [UIdx] => by
      rw [Real.norm_of_nonneg (by unfold power; positivity)]
      exact h (core_state x) (core_state y) (core_state z))) |>.mono ?_
  rw [loss_spec, loss_spec]
  obtain ⟨a, b, c⟩ := tall n
  rarith [a, b, c, height_pos, height_small]

def daybreak : CM 4 →L[ℝ] Mat 4 4 := LinearMap.toContinuousLinearMap {
  toFun A := A.map Complex.re
  map_add' _ _ := rfl
  map_smul' _ _ := by ext; simp
}

lemma into {f : Hy Pert} (hf : Ev (RSec.Exact f))
    (h : ∀ (n : ℕ) (a : Hy (V 4)),
      RPrice (p - n*Uₘ) (jnorm n f a)) :
    Mist s Uₘ p (ReT f) := fun a _ =>
  have l : Faint p Uₘ f a :=
    ⟨hf.mono (fun hf => .of_forall fun _ => hf.smooth.contDiffAt),
      fun n => (h n a).of_le_real (.of_forall (iteratedFDeriv_le_jnorm le_rfl))⟩
  l.map daybreak

lemma ray {u : Hy GravPair} (hs : ∀ [UIdx], u.State)
    (h : ∀ n : ℕ, RPrice (p-Uₘ/10-n*Uₘ/10) (power (loss n) u)) :
    Mist s Uₘ (p-Uₘ/3) (ReT (med1 u)) := by
  refine into (.of_forall (exact1 hs)) fun n a => ?_
  obtain ⟨C, _, e⟩ := estimate1 n
  refine (((const C).mul (h n)).of_le_real (.of_forall ?_)).mono (by price [(tall n).2.2])
  intro; rw [Real.norm_of_nonneg (jnorm_nonneg ..)]; exact e hs a

lemma solo_mist (hx : RPrice p x) : Mist s Uₘ (p-Uₘ/3) (solo x) :=
  ray (core_state x) hx.lost

lemma duet_mist (hx : RPrice p x) (hy : RPrice q y) :
    Mist s Uₘ (p+q-Uₘ/3) (duet x y) := by
  refine into (.of_forall (exact2 (core_state x) (core_state y))) fun n a => ?_
  obtain ⟨C, _, e⟩ := estimate2 n
  have h := ((const C).mul (hx.lost n)).mul (hy.lost n)
  refine (h.of_le_real (.of_forall ?_)).mono (by price [(tall n).2.2])
  intro; rw [Real.norm_of_nonneg (jnorm_nonneg ..)]; exact e (core_state x) (core_state y) a

lemma trio_mist (hx : RPrice p x) (hy : RPrice q y) (hz : RPrice r z) :
    Mist s Uₘ (p+q+r-Uₘ/3) (trio x y z) := by
  refine into (.of_forall (exact3 (core_state x) (core_state y) (core_state z))) fun n a => ?_
  obtain ⟨C, _, e⟩ := estimate3 n
  have h := (((const C).mul (hx.lost n)).mul (hy.lost n)).mul (hz.lost n)
  refine (h.of_le_real (.of_forall ?_)).mono (by price [(tall n).2.2])
  intro; rw [Real.norm_of_nonneg (jnorm_nonneg ..)]
  exact e (core_state x) (core_state y) (core_state z) a

lemma high_mist (hx : RPrice p x) (hy : RPrice q y) (hz : RPrice r z) :
    Mist s Uₘ (p+q+r-Uₘ/3) (high x y z) :=
  ray (climb_state x y z) (hx.climb_back hy hz)

lemma crest_mist (hx : RPrice p x) (hy : RPrice q y) (hz : RPrice r z) :
    Mist s Uₘ (p+q+r-Uₘ/2) (crest (-s) x y z) := by
  have ht := (Mist.time (s := s) width_pos.le).smul (.const (.const (2*π)⁻¹))
  refine ((hx.trio_mist hy hz).mono (by price [])).add ?_
  simp only [div_eq_mul_inv]
  exact (ht.smul (hx.high_mist hy hz)).mono (by price [])

end RPrice

end

/-!
## Putting the two gauge changes together
-/

section
open Trine Tune

/-- A linear operation equal to identity to the stated price. -/
def Flect (s : Hy ℝ) (a : ℝ) (V : Hy RepMap) : Prop :=
  ∀ {g : Hy Rep} {r}, Mist s Uₘ r g →
    Mist s Uₘ r (V g) ∧ Mist s Uₘ (r+a) (V g - g)

lemma Fleck.flect {s p} {φ : Hy Brush} {u : Hy (V 4 → ℝ)}
    (h : Fleck s Uₘ p φ u) {a} (ha : a ≤ p-Uₘ) : Flect s a (tugMap φ u) :=
  fun hg => ⟨h.pull hg, (h.pull_err hg).mono (add_le_add le_rfl ha)⟩

variable {s t : Hy ℝ} {g k : Hy Rep} {a r : ℝ}

section
variable {V : Hy RepMap}

lemma Flect.on_sub (h : Flect s a V) (hg : Mist s Uₘ r (g-k)) :
    Mist s Uₘ r (V g - V k) :=
  (h hg).1.eq (.of_forall (map_sub ..))

lemma Flect.recenter (h : Flect s a V) (hd : RPrice (-4) (s-t)) : Flect t a V := by
  intro g r hg
  have e := h (hg.recenter (hd.neg.congr (.of_forall (neg_sub ..))))
  exact ⟨e.1.recenter hd, e.2.recenter hd⟩
end

variable [OptNorm]

def Spindle.twist [UIdx] (m : Spindle) (s : ℝ) := tugMap (m.wind s) 1

def Postcard.veil [UIdx] (p : Postcard) := tugMap (id+p.ink) (Dew.gain p.ink)

variable [Collar.Theory] [Collar.ShiftAPI]

lemma Quiet.twist {m : Hy Spindle} (h : Quiet m) :
    Flect s (0.998*Pₘ) (m.twist s) := h.fleck.flect (by price [])

variable {p q : Family Postcard}

lemma Safe.veil (hp : Safe p) : Flect s (0.498*Pₘ) p.veil :=
  hp.spray.fleck.flect (by price [])

variable [SecMetric]

namespace Postcard
variable [UIdx] (p : Postcard) (s : ℝ)

def sheet := stage p.tune glow
def line (x) := field (-s) p.tune x glow

/-- Approximating metric, in lab gauge. -/
def day := p.veil (p.twist s p.sheet)

/-- Real Jacobi field approximation, in lab gauge. -/
def beam (x) := p.veil (p.twist s (p.line s x))

/-- Through first order (pull still exact). -/
def flash (x) := p.veil (solo x + glow • duet x p.tune)

variable [SecNorm] [Ward.MetricTheory] [OscAPI]

lemma beam_add (x y) : p.beam s (x+y) = p.beam s x + p.beam s y := by
  simp only [beam, line, field_add, map_add]

lemma beam_mul (c : ℝ) (x) : p.beam s (c • x) = c • p.beam s x := by
  simp only [beam, line, field_mul, map_smul]

lemma beam_re (x) : p.beam s (re x) = p.beam s x := by
  simp only [beam, line, field_re]

end Postcard

variable [SecNorm] [Ward.MetricTheory] [OscAPI] [SchAPI]
variable {x : BTune}

namespace Safe
variable (hp : Safe p)
include hp

lemma solo0 : Mist s Uₘ (-Uₘ) (Trine.solo p.tune) :=
  hp.tune.solo_mist.mono (by price [])

lemma duet0 : Mist s Uₘ (-Uₘ) (Trine.duet p.tune p.tune) :=
  (hp.tune.duet_mist hp.tune).mono (by price [])

lemma sheet : Mist s Uₘ (0.499*Pₘ) (p.sheet - bg) :=
  (Mistake.append_price .alpha (by price []) hp.solo0 hp.duet0).mono (by price [])

lemma twisted : Mist s Uₘ (1.497*Pₘ) (p.twist s p.sheet - (p.sheet + (p.base-bg))) :=
  ((hp.spindle.twist hp.sheet).2.mono (by price [])).eq (.of_forall (by
    intro
    rw [map_sub, show p.twist s bg = p.base from Typhon.tug_wind ..]
    abel))

section
variable (hx : RPrice 0 x)
include hx

omit hp in
lemma free : Mist s Uₘ (-Uₘ) (Trine.solo x) :=
  hx.solo_mist.mono (by price [])

lemma part : Mist s Uₘ (-Uₘ) (Trine.duet x p.tune) :=
  (hx.duet_mist hp.tune).mono (by price [])

lemma peak : Mist s Uₘ (-Uₘ) (crest (-s) x p.tune p.tune) :=
  (hx.crest_mist hp.tune hp.tune).mono (by price [])

lemma line : Mist s Uₘ (-Uₘ) (p.line s x) :=
  Mistake.poly_price .alpha (by price []) (free hx) (hp.part hx) (hp.peak hx)

lemma beam : Mist s Uₘ (-Uₘ) (p.beam s x) :=
  (hp.veil (hp.spindle.twist (hp.line hx)).1).1

lemma lit : Mist s Uₘ (0.499*Pₘ) (p.line s x - solo x) :=
  (Mistake.append_price .alpha (by price []) (hp.part hx) (hp.peak hx)).mono (by price [])

lemma through : Mist s Uₘ (0.997*Pₘ) (p.beam s x - p.flash x) := by
  refine Flect.on_sub hp.veil (((hp.spindle.twist (hp.line hx)).2.mono (by price [])).sub_trans ?_)
  exact (((hp.peak hx).scale (Mistake.sq_half .alpha)).mono (by price [])).eq (.of_forall (by
    intro; rw [Postcard.line, field, jet, add_sub_cancel_left]))

lemma first : Mist s Uₘ (0.497*Pₘ) (p.beam s x - solo x) := by
  have e := hp.spindle.twist (s := s) (hp.line hx)
  exact (((hp.veil e.1).2.mono (by price [])).sub_trans
    (e.2.mono (by price []))).sub_trans ((hp.lit hx).mono (by price []))

/-- The Jacobi estimate including preparation at the wall. -/
theorem mark [WAction.Theory] [FG.Theory] :
    Mark s Uₘ (1.499*Pₘ) (p.day s) (p.beam s x) := by
  have m : Mark s Uₘ (1.499*Pₘ) p.sheet (p.line s x) :=
    (@Trine.mark _ _ _ _ _ _ _ _ _ _ _ (fun [_] => inferInstance) _ _ _ _
      width_pos .alpha (by price []) hp.solo0 hp.duet0
      (free hx) (hp.part hx) (hp.peak hx)).mono (by price [])
  refine (m.pull hp.spindle.fleck (by price []) ?_).pull hp.spray.fleck (by price []) ?_
  · exact .of_forall ⟨Typhon.smooth_wind .., contDiff_const, fun _ => zero_lt_one, fun y => by
      rw [Spindle.wind, Typhon.z_wind, Pi.one_apply, one_mul]⟩
  · filter_upwards [hp.spray.pristine, hp.spray.pos] with _ h k
    exact ⟨contDiff_id.add h.smooth, h.gain_cd, k, h.ratio⟩

end
end Safe

namespace Safe
variable (hp : Safe p)
include hp

lemma ice_beam [TT.Theory] :
    Ev (∀ s x, reflector (p.beam s x) = p.beam s (inv x)) := by
  have h := hp.spray
  filter_upwards [h.pristine, h.ice_lens, h.ice_gain, hp.nice] with _ h hl hg k s x
  have d : Differentiable ℝ (id+p.ink) := (contDiff_id.add h.smooth).differentiable (by simp)
  have e : ContDiff ℝ ∞ (p.wind s) := Typhon.smooth_wind ..
  have u := e.differentiable (by simp)
  change reflector (tug (id+p.ink) _ (tug (p.wind s) 1 (field _ _ x _))) = _
  rw [← tug_reflector, tug_comm d d ice.differentiable hl hg,
    tug_comm u u ice.differentiable (Typhon.ice_wind _ _ _) (show ∀ y, (1:V 4 → ℝ) (ice y) =
      (1:V 4 → ℝ) y from fun _ => rfl), tug_reflector, inv_field,
    show inv p.tune = p.tune from k.even]
  rfl

lemma flash_period : Ev (∀ x, Function.Periodic (p.flash x) (tx (2*π) 0)) := by
  have h := hp.spray
  filter_upwards [h.pristine, h.shift, h.gain_period] with _ h hl hg x
  have d : Differentiable ℝ (id+p.ink) := (contDiff_id.add h.smooth).differentiable (by simp)
  let f := solo x + glow • duet x p.tune
  have e : tug (· + tx (2*π) 0) 1 f = f := by
    rw [tug_add_right]; funext y
    simp only [f, Pi.add_apply, Pi.smul_apply, solo_periodic, duet_periodic]
  have k := tug_comm d d (τ:=(· + tx (2*π) 0)) (differentiable_id.add_const _) hl hg f
  rw [e, tug_add_right] at k
  exact congrFun k

lemma wall : Ev (∀ s y, defZ y = 0 → p.day s y = p.base y) := by
  refine hp.spray.pristine.mono ?_
  intro _ h s y hy
  have k := h.collar y hy
  have e : id + p.ink =ᶠ[𝓝 y] id :=
    k.mono fun _ hk => by rw [Pi.add_apply, hk, Pi.zero_apply, add_zero]
  have j : jacmat (id+p.ink) y = 1 := (congrArg jacLin e.fderiv_eq).trans jacmat_id
  have hw : defZ (p.wind s y) = 0 := (Typhon.z_wind ..).trans hy
  change tug (id+p.ink) (Dew.gain p.ink) (tug (p.wind s) 1 (stage _ _)) y = _
  rw [tug, e.eq_of_nhds, j, Dew.gain_one k.eq_of_nhds, lever_app]
  simp only [one_pow, inv_one, one_smul, id_eq, pull, Matrix.transpose_one, one_mul, mul_one]
  rw [← show tug (p.wind s) 1 bg = p.base from Typhon.tug_wind ..,
    tug_one, tug_one, stage_wall _ _ hw]

end Safe
end

/-!
## Moving the window
-/

lemma margin : Ev (low ≤ mid/2) := by
  have h [UIdx] : mid = stepR (-height) := by
    rw [mid, M, ← Real.rpow_mul d_pos.le, mul_neg, stepR_eq]; rfl
  have b := ((RPrice.step (-(c 175 : ℝ))).mul (.const (2:ℝ))).le
    (show -height < _ by rarith [c_low_height])
  refine b.mono fun hb => ?_
  rw [h, low_step]
  exact (le_div_iff₀ zero_lt_two).mpr ((le_abs_self _).trans hb)

open Tune Trine
variable [OptNorm] [SecMetric] [SecNorm] [Ward.MetricTheory] [OscAPI] [SchAPI]
variable [Collar.Theory] [Collar.ShiftAPI]
variable {s t : Hy ℝ} {p q : Family Postcard} {m : Hy Spindle} {x : BTune}

section
variable [UIdx]

lemma solo_sub (x y) : solo (x-y) = solo x - solo y :=
  eq_sub_iff_add_eq.mpr (by rw [← solo_add, sub_add_cancel])

lemma duet_gap (x y z) : duet x y - duet x z = duet (y-z) x :=
  (eq_sub_iff_add_eq.mpr (by rw [duet_swap x z, ← duet_add, sub_add_cancel, duet_swap])).symm

lemma crest_sub (t x y a b) :
    crest t x a b - crest t y a b = crest t (x-y) a b :=
  (eq_sub_iff_add_eq.mpr (by rw [← crest_add, sub_add_cancel])).symm

lemma crest_gap (t x y z) :
    crest t x y y - crest t x z z = crest t (y-z) y x + crest t (y-z) x z := by
  rw [← crest_sub, ← crest_sub, crest_cycle _ z y, sub_add_sub_cancel,
    crest_cycle _ x y, crest_cycle _ z x]

def sigh : ℝ := glow^2 / (4*π)

def Postcard.rise (p : Postcard) (x) := sigh • high x p.tune p.tune

lemma Postcard.slide (p : Postcard) (x s t) :
    p.line s x - p.line t x = (t-s) • p.rise x := by
  rw [line, line, field_shift, rise, sigh, smul_smul]
  congr 1; ring

end

namespace Rhyme
variable (h : Rhyme s p q) (hp : Safe p) (hq : Safe q)
variable (hx : RPrice 0 x)
include h

lemma recenter (hd : RPrice (-4) (s-t)) : Rhyme t p q :=
  ⟨h.spindle, Mist.recenter h.alike hd, h.tune⟩

include hp hq hx

lemma line : Mist s Uₘ (1.496*Pₘ) (p.line s x - q.line s x) := by
  have a := (h.tune.duet_mist (s := s) hx).scale RPrice.alpha
  have b := h.tune.crest_mist (s := s) hp.tune hx
  have c := h.tune.crest_mist (s := s) hx hq.tune
  have d := (b.add (c.mono (by price []))).scale (Mistake.sq_half .alpha)
  refine ((a.mono (by price [])).add (d.mono (by price []))).eq (.of_forall ?_)
  intro
  rw [← duet_gap, ← crest_gap]
  simp only [Postcard.line, field, jet, smul_sub]; abel

lemma beam : Mist s Uₘ (1.495*Pₘ) (p.beam s x - q.beam s x) := by
  have a := Flect.on_sub hp.veil (Flect.on_sub hp.spindle.twist (h.line hp hq hx))
  have b : Mist s Uₘ _ (p.veil (p.twist s (q.line s x)) - q.veil (p.twist s (q.line s x))) :=
    hp.spray.diff hq.spray h.alike (hp.spindle.twist (hq.line hx)).1
  refine ((a.mono (by price [])).sub_trans (b.mono (by price []))).eq (h.spindle.mono fun e => ?_)
  rw [Postcard.beam, Postcard.beam, e]

end Rhyme

def Spindle.incline [UIdx] (m : Spindle) (s t : ℝ) : RepMap :=
  m.twist s - m.twist t

lemma Spindle.incline_app [UIdx] (m : Spindle) (s t g) :
    m.incline s t g = m.twist s g - m.twist t g := rfl

namespace Quiet
variable (hm : Quiet m) (hd : RPrice (-4) (s-t))
include hm hd

lemma recent : Flect s (0.998*Pₘ) (m.twist t) :=
  Flect.recenter hm.twist hd.revGap

lemma incline {r : ℝ} {g : Hy Rep} (hg : Mist s Uₘ r g) :
    Mist s Uₘ (r+0.998*Pₘ) (m.incline s t g) :=
  (hm.twist hg).2.sub_trans (hm.recent hd hg).2.sub_symm

variable [CombTheory] [TT.Theory] (hx : RPrice 0 x)
include hx

lemma rigid :
    Mist s Uₘ (1.98*Pₘ) (m.incline s t (solo x) - (s-t) • solo (m.whirl x)) := by
  have a := (hm.recent hd (hm.drift hx hd).solo_mist).2
  have b := (hm.remainder hx hd).solo_mist (s := s)
  refine ((a.mono (by price [])).add (b.mono (by price []))).eq (.of_forall ?_)
  intro
  have k : m.twist t (solo (m.gust x (s-t))) = m.twist s (solo x) :=
    (Typhon.solo_wind ..).symm
  rw [solo_sub, map_sub, k, Spindle.incline_app, solo_sub, solo_sub, solo_mul]
  abel

end Quiet

namespace Safe
variable (hp : Safe p) (hx : RPrice 0 x) (hd : RPrice (-4) (s-t))
include hp hx hd

lemma slide :
    Mist s Uₘ (0.998*Pₘ) (p.line s x - p.line t x) := by
  have ha : RPrice Pₘ sigh :=
    ((RPrice.alpha.pow 2).mul (.const (4*π)⁻¹)).mono (by push_cast; price [])
  have h := ((hx.high_mist (s:=s) hp.tune hp.tune).scale ha).scale hd.revGap
  exact (h.mono (by price [])).eq (.of_forall (Postcard.slide ..).symm)

lemma slide_twist :
    Mist s Uₘ (0.997*Pₘ) (p.twist s (p.line s x) - p.twist t (p.line t x)) := by
  have a := hp.spindle.incline hd (hp.line hx)
  have b := Flect.on_sub (hp.spindle.recent hd) (hp.slide hx hd)
  exact (a.mono (by price [])).sub_trans (b.mono (by price []))

variable [CombTheory] [TT.Theory]

lemma slide_correction :
    Mist s Uₘ (1.496*Pₘ)
      (p.twist s (p.line s x) - p.twist t (p.line t x) -
        (s-t) • (solo (p.whirl x) - p.rise x)) := by
  have a := hp.spindle.incline hd (hp.lit hx)
  have b := hp.spindle.rigid hd hx
  have c := (hp.spindle.recent hd (hp.slide hx hd)).2
  refine (((a.mono (by price [])).add (b.mono (by price []))).add (c.mono (by price []))).eq
    (.of_forall ?_)
  intro
  rw [map_sub, map_sub, Postcard.slide, smul_sub, ← neg_sub s t, neg_smul]
  simp only [Spindle.incline_app]
  abel

lemma slide_veil :
    Mist s Uₘ (1.495*Pₘ)
      (p.beam s x - p.beam t x - (s-t) • (solo (p.whirl x) - p.rise x)) := by
  have a := (hp.veil (hp.slide_twist hx hd)).2
  refine ((a.mono (by price [])).sub_trans
    ((hp.slide_correction hx hd).mono (by price []))).eq (.of_forall ?_)
  intro; rw [map_sub]; rfl

lemma slide_cards (hq : Safe q) (h : Rhyme s p q) :
    Mist s Uₘ (1.495*Pₘ)
      (p.beam s x - q.beam t x - (s-t) • (solo (p.whirl x) - p.rise x)) :=
  ((hp.slide_veil hx hd).add (((h.recenter hd).beam hp hq hx).recenter hd.revGap)).eq
    (.of_forall (by intro; abel))

end Safe

variable [TT.Theory]

def Postcard.tick [UIdx] (p : Postcard) : Op := J.comp p.meter.motor

section
variable [UIdx]

lemma Postcard.tick_eq (p : Postcard) (x) :
    p.tick x = p.whirl x - sigh • pulse p.tune x := by
  have h : flick * (8*qOpt)⁻¹ = sigh := by
    unfold flick sigh
    have := OptNorm.pos
    field_simp
    ring
  rw [tick, ContinuousLinearMap.comp_apply, Meter.J_motor, smul_sub,
    smul_smul, Spindle.whirl, Spindle.clock, Spindle.axis, cardLie_smul, ← h]; rfl

lemma Postcard.correction {p : Postcard} (hp : p.meter.Nice)
    (h : low ≤ mid/2) {x} (hx : cut (mid/2) x = x) :
    solo (p.whirl x) - p.rise x = solo (p.tick x) := by
  have he : Tune.real p.tune := hp.real
  have real : Reality (pulse p.tune) := fun y => by rw [pulse_rev, he]
  have hi : solo (pulse p.tune x) = high x p.tune p.tune := by
    have k : cut (mid/2) (re x) = re x := by rw [Reality.re (rev_cut _), hx]
    have g : cut (low/2) p.tune = p.tune := hp.band
    rw [solo, core, ← real.re, data_pulse g k (by rarith [h]), high, climb, core_eq he]; rfl
  rw [tick_eq, solo_sub, solo_mul, hi, rise]

end

/-- Coherence. Upon changing centers, the column difference includes
a small secular correction, given by a free metric in the direction
of the (past-time) generator with this signed time difference.
There is no leakage over the frequency cutoff on the input sub-band. -/
theorem Safe.coherent [CombTheory] (hp : Safe p) (hq : Safe q) (h : Rhyme s p q)
    (hd : RPrice (-4) (s-t)) (hx : RPrice 0 x) (hb : Ev (cut (mid/2) x = x)) :
    Mist s Uₘ (1.495*Pₘ)
      (p.beam s x - q.beam t x - (s-t) • solo (p.tick x)) := by
  refine (hp.slide_cards hx hd hq h).eq ?_
  filter_upwards [hp.nice, margin, hb] with _ a b c
  rw [Postcard.correction a b c]

end
end

end OAI.MathematicalPhysics.VacuumCollapse.SmoothBranching.ADS.Wave.WStable
