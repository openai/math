module

public import OAI.MathematicalPhysics.VacuumCollapse.SmoothBranching.Rig.Pulse.Eye
public import OAI.MathematicalPhysics.VacuumCollapse.SmoothBranching.UltraChord
public import OAI.MathematicalPhysics.VacuumCollapse.SmoothBranching.ManRound
import OAI.MathematicalPhysics.VacuumCollapse.SmoothBranching.ManRoundHeight
import Mathlib.Analysis.Calculus.BumpFunction.Normed
import Mathlib.Analysis.Calculus.BumpFunction.InnerProduct
import Mathlib.MeasureTheory.Integral.IntervalIntegral.FundThmCalculus

/-!
# Angular geometry for the WKB pulse

See Mk2.1. Use an angular integral written in redundant
Cartesian coordinates. This file sets up this integral and handles
the measure and geometry behind the estimates, in particular why the
stationary phase factor is r/R and why the relevant phases have a single
uniformly nondegenerate angular critical point in a small cap.
-/

namespace OAI.MathematicalPhysics.VacuumCollapse.SmoothBranching.Rig.Pulse.WKB

set_option autoImplicit false

public section
noncomputable section
open scoped PJ Ultra.Grow

open MeasureTheory Set Filter Ultra
open scoped ContDiff Topology FastInstances FastInstances.Normed

local notation "Y" => V 3
local notation "Z" => V 4

/-! ## Angular integral in Cartesian coordinates -/

@[expose] def ringSet : Set Y := rad ⁻¹' Icc (1/2) 2

lemma compact_ring : IsCompact ringSet :=
  (isCompact_rad_le _).of_isClosed_subset (isClosed_Icc.preimage continuous_rad)
    (preimage_mono Icc_subset_Iic_self)

lemma ring_ne {n : Y} (hn : n ∈ ringSet) : n ≠ 0 :=
  rad_pos_iff.mp (lt_of_lt_of_le (by norm_num) hn.1)

private def button : ContDiffBump (1 : ℝ) :=
  ⟨1/4,1/2,by norm_num,by norm_num⟩

private lemma button_sub : Function.support (button.normed volume) ⊆ Icc (1/2) 2 := by
  rw [ContDiffBump.support_normed_eq, Real.ball_eq_Ioo]
  exact Ioo_subset_Icc_self.trans (Icc_subset_Icc (by norm_num [button]) (by norm_num [button]))

private def radial (a : ℝ) := button.normed volume a / a^2

def buttonWeight (n : Y) := radial (rad n)

lemma button_congr {m n : Y} (h : rad m = rad n) : buttonWeight m = buttonWeight n :=
  congrArg radial h

lemma button_ring : ∀ n, n ∉ ringSet → buttonWeight n = 0 := by
  intro n hn
  have h : button.normed volume (rad n) = 0 := not_not.mp fun h => hn (button_sub h)
  rw [buttonWeight, radial, h, zero_div]

lemma button_cd : ContDiff ℝ ∞ buttonWeight := by
  rw [contDiff_iff_contDiffAt]
  intro n
  by_cases hn : n ∈ ringSet
  · have hr := contDiffAt_rad (k := ∞) (ring_ne hn)
    exact (button.contDiff_normed.contDiffAt.comp n hr).div (hr.pow _) <|
      pow_ne_zero _ (rad_pos_iff.mpr (ring_ne hn)).ne'
  · exact contDiffAt_const.congr_of_eventuallyEq <|
      (compact_ring.isClosed.isOpen_compl.eventually_mem hn).mono button_ring

section
variable {E : Type} [NormedAddCommGroup E] [NormedSpace ℝ E] [CompleteSpace E]

private lemma angular {f : Y → E} {g : ℝ → ℝ}
    (hi : Integrable fun n : Y => g (rad n) • f (dir n)) :
    (∫ n, g (rad n) • f (dir n)) =
      (∫ a in Ioi (0 : ℝ), a^2 * g a) • ∫ n, f n ∂roundArea 3 := by
  rw [Round.integral_polar hi, ← integral_smul_const]
  refine setIntegral_congr_fun measurableSet_Ioi fun a ha => ?_
  rw [mul_smul, ← integral_smul (g a)]
  refine congrArg (fun x : E => a^2 • x) ?_
  refine integral_congr_ae (Round.ae_unit.mono fun n hn => ?_)
  dsimp only
  rw [rad_smul, dir_smul ha, abs_of_pos ha, dir_eq hn, hn, mul_one]

private lemma mass : (∫ a in Ioi (0 : ℝ), a^2 * radial a) = 1 := by
  calc
    _ = ∫ a in Ioi (0 : ℝ), button.normed volume a := by
      refine setIntegral_congr_fun measurableSet_Ioi fun a (ha : 0 < a) => ?_
      rw [radial, mul_div_cancel₀ _ (by positivity)]
    _ = ∫ a, button.normed volume a :=
      setIntegral_eq_integral_of_forall_compl_eq_zero fun _ ha =>
        not_not.mp fun h => ha (lt_of_lt_of_le (by norm_num) (button_sub h).1)
    _ = 1 := button.integral_normed

private lemma button_average {f : Y → E} (hf : Continuous f) :
    (∫ n, buttonWeight n • f (dir n)) = ∫ n, f n ∂roundArea 3 := by
  have c : ContinuousOn (fun n => buttonWeight n • f (dir n)) ringSet :=
    button_cd.continuous.continuousOn.smul <|
      hf.comp_continuousOn fun _ hn =>
        (differentiableAt_dir (ring_ne hn)).continuousAt.continuousWithinAt
  unfold buttonWeight
  rw [angular, mass, one_smul]
  refine (c.integrableOn_compact compact_ring).integrable_of_forall_notMem_eq_zero ?_
  intro n hn
  rw [button_ring n hn, zero_smul]

/-- Recover Cartesian volume integration exactly, using weighted integrals
in radial then redundant angular coordinates. -/
lemma radial_sum {f : Y → E} (hf : Continuous f) (hc : HasCompactSupport f)
    {χ : ℝ → ℝ} (hχ : ∀ a, a ≤ 0 → χ a = 0)
    {g : ℝ → Y → E}
    (he : ∀ a, 0 < a → ∀ n ∈ ringSet, χ a • g a n = a^2 • f (a • dir n)) :
    (∫ a, χ a • ∫ n, buttonWeight n • g a n) = ∫ n, f n := by
  rw [Round.integral_polar (hf.integrable_of_hasCompactSupport hc)]
  rw [← setIntegral_eq_integral_of_forall_compl_eq_zero (s := Ioi 0)]
  · refine setIntegral_congr_fun measurableSet_Ioi fun a ha => ?_
    have c : Continuous (fun n => f (a • n)) := by fun_prop
    rw [← button_average c, ← integral_smul, ← integral_smul]
    refine integral_congr_ae (.of_forall fun n => ?_)
    dsimp only
    by_cases hn : n ∈ ringSet
    · rw [smul_comm, he a ha n hn, smul_comm]
    · rw [button_ring n hn, zero_smul, zero_smul, smul_zero, smul_zero]
  · intro a ha
    rw [hχ a (not_lt.mp ha), zero_smul]
end

/-! ## Angular volume -/

@[expose] def decay (h : ℝ) (w v : Y) : ℝ :=
  2 * h^4 / (h^2 + rad (v - w)^2)^2

lemma angle_sq {v w : Y} (hv : rad v = 1) (hw : rad w = 1) :
    rad (v - w)^2 = 2 * (1 - w ⬝ᵥ v) := by
  rw [rad_sq, sub_dotProduct, dotProduct_sub, dotProduct_sub,
    ← rad_sq, ← rad_sq, hv, hw, dotProduct_comm v w]
  ring

section
variable {h : ℝ} {w : Y}

private lemma decay_area (hh : 0 < h) (hw : rad w = 1) :
    (∫ v, decay h w v ∂roundArea 3) ≤ 2 * Real.pi * h^2 := by
  let d (t : ℝ) := h^2 + 2 * (1 - t)
  let g (t : ℝ) := 2 * h^4 / (d t)^2
  have hm : Measurable g := by unfold g d; fun_prop
  have hl : (-1:ℝ) ≤ 1 := by norm_num
  have dp t (ht : t ∈ uIcc (-1:ℝ) 1) : 0 < d t :=
    add_pos_of_pos_of_nonneg (by positivity)
      (mul_nonneg (by norm_num) (sub_nonneg.mpr ((uIcc_of_le hl ▸ ht).2)))
  have c : ContinuousOn g (uIcc (-1:ℝ) 1) :=
    continuousOn_const.div
      ((show Continuous d by unfold d; fun_prop).continuousOn.pow 2)
      (fun t ht => pow_ne_zero _ (dp t ht).ne')
  have dg t (ht : t ∈ uIcc (-1:ℝ) 1) :
      HasDerivAt (fun s => h^4 / d s) (g t) t := by
    have dd : HasDerivAt d (2 * -1) t :=
      ((hasDerivAt_id' t).const_sub 1 |>.const_mul 2).const_add _
    convert! (hasDerivAt_const t (h^4)).div dd (dp t ht).ne' using 1
    unfold g
    ring
  have he : decay h w =ᵐ[roundArea 3] fun v => g (w ⬝ᵥ v) :=
    Round.ae_unit.mono fun v hv => by simp only [decay, g, d, angle_sq hv hw]
  rw [integral_congr_ae he, Round.integral_height hw hm.aestronglyMeasurable,
    ← integral_Ioc_eq_integral_Ioo, ← intervalIntegral.integral_of_le hl,
    intervalIntegral.integral_eq_sub_of_hasDerivAt dg c.intervalIntegrable,
    smul_eq_mul]
  apply mul_le_mul_of_nonneg_left _ (by positivity)
  have dn := (dp _ left_mem_uIcc).le
  apply le_trans (sub_le_self _ (by positivity))
  rw [show d 1 = h^2 by simp [d], div_le_iff₀ (by positivity)]
  exact le_of_eq (by ring)

lemma decay_integrable (hh : 0 < h) (w : Y) :
    IntegrableOn (fun n => decay h w (dir n)) ringSet := by
  have c : Continuous (decay h w) :=
    continuous_const.div ((continuous_const.add
      ((continuous_rad.comp (continuous_id.sub continuous_const)).pow 2)).pow 2)
      (fun v => by dsimp; positivity)
  exact (c.comp_continuousOn fun _ hn =>
      (differentiableAt_dir (ring_ne hn)).continuousAt.continuousWithinAt
    ).integrableOn_compact compact_ring

lemma decay_integral :
    ∃ C : ℝ, ∀ {h : ℝ}, 0 < h → ∀ {w : Y}, rad w = 1 →
      (∫ n in ringSet, decay h w (dir n)) ≤ C * h^2 := by
  let g := (Icc (1/2:ℝ) 2).indicator fun _ => (1:ℝ)
  let D := ∫ a in Ioi (0 : ℝ), a^2 * g a
  refine ⟨D * (2 * Real.pi), ?_⟩
  intro h hh w hw
  have E : (ringSet.indicator fun n => decay h w (dir n)) =
      fun n => g (rad n) • decay h w (dir n) := by
    funext n
    simp [indicator, g, ringSet]
  rw [← integral_indicator compact_ring.measurableSet, E, angular, smul_eq_mul, mul_assoc]
  · apply mul_le_mul_of_nonneg_left (decay_area hh hw)
    exact integral_nonneg fun a => mul_nonneg (sq_nonneg _) (indicator_nonneg (fun _ _ => zero_le_one) _)
  · rw [← E]
    exact (decay_integrable hh w).integrable_indicator compact_ring.measurableSet

/-! ## Rotating a critical direction -/

private def flip (w : Y) : Y →ₗ[ℝ] Y where
  toFun x := x - (2 * (w ⬝ᵥ x)) • w
  map_add' x y := by rw [dotProduct_add, mul_add, add_smul]; abel
  map_smul' t x := by
    rw [dotProduct_smul, smul_eq_mul, RingHom.id_apply, smul_sub,
      smul_smul, mul_left_comm 2 t]

private lemma rad_flip (hw : rad w = 1) (n : Y) :
    rad (flip w n) = rad n := by
  apply (sq_eq_sq₀ (rad_nonneg _) (rad_nonneg _)).mp
  change rad (_ - _ • _) ^ 2 = _
  rw [rad_sq, rad_sq, sub_dotProduct, smul_dotProduct, dotProduct_sub,
    dotProduct_sub, dotProduct_smul, dotProduct_smul, ← rad_sq w, hw,
    dotProduct_comm n w]
  simp only [smul_eq_mul]
  ring

def rotate (w v : Y) : Y →ₗ[ℝ] Y := (flip (dir (w + v))).comp (flip w)

lemma rotate_self (hw : rad w = 1) (n : Y) : rotate w w n = n := by
  rw [rotate, ← two_smul ℝ w, dir_smul (by norm_num : (0:ℝ)<2), dir_eq hw]
  simp only [flip, LinearMap.comp_apply, LinearMap.coe_mk, AddHom.coe_mk]
  rw [dotProduct_sub, dotProduct_smul, smul_eq_mul, ← rad_sq w, hw]
  module

lemma rotate_to {v : Y} (hw : rad w = 1) (hv : rad v = 1)
    (hne : w + v ≠ 0) : rotate w v w = v := by
  have fw : flip w w = -w := by
    change w - _ • w = -w
    rw [← rad_sq, hw]
    module
  have k : 2 * ((w + v) ⬝ᵥ w) = rad (w + v)^2 := by
    rw [rad_sq, add_dotProduct, add_dotProduct, dotProduct_add, dotProduct_add,
      dotProduct_comm v w, ← rad_sq, ← rad_sq, hw, hv]
    ring
  rw [rotate, LinearMap.comp_apply, fw, map_neg]
  change -(w - _ • _) = v
  rw [dir, smul_dotProduct, smul_eq_mul, mul_left_comm, k,
    inv_mul_eq_div, sq, mul_div_cancel_right₀ _ (rad_pos_iff.mpr hne).ne',
    smul_inv_smul₀ (rad_pos_iff.mpr hne).ne']
  abel

lemma button_rotate {E : Type} [NormedAddCommGroup E] [NormedSpace ℝ E]
    {v : Y} (hw : rad w = 1) (hne : w + v ≠ 0) (f : Y → E) :
    (∫ n, buttonWeight n • f (rotate w v n)) = ∫ n, buttonWeight n • f n := by
  have hr n : rad (rotate w v n) = rad n :=
    (rad_flip (rad_dir hne) _).trans (rad_flip hw n)
  have he := Round.orthogonal_volume _ hr
  rw [← he.integral_comp _ (fun n => buttonWeight n • f n)]
  · exact integral_congr_ae (.of_forall fun n => by dsimp; rw [button_congr (hr n)])
  · apply he.measurable.measurableEmbedding
    intro x y h
    rw [← sub_eq_zero, ← rad_eq_zero, ← hr, rad_eq_zero, map_sub, h, sub_self]

lemma twice_rad (hw : rad w = 1) : rad (w + w) = 2 := by
  rw [← two_smul ℝ w, rad_smul, hw]; norm_num

end

variable {b : Budget}
  {X : Type} [NormedAddCommGroup X] [NormedSpace ℝ X]

lemma jet_rotate {x : Hy X} {w : Hy Y} {v n : Hy (X → Y)} {A : Hy ℝ}
    (hw : Ev (rad w = 1 ∧ v x = w))
    (hv : AllJetAt b 1 v x) (hn : AllJetAt b A n x) :
    AllJetAt b A (fun y => rotate w (v y) (n y)) x := by
  have hr : Ev (rad (w + v x) = 2) :=
    hw.mono fun h => by rw [h.2, twice_rad h.1]
  have nw : Ev (‖w‖ ≤ 1) := hw.mono fun h => (norm_le_rad w).trans h.1.le
  have p : AllJetAt b 1 (fun y => w + v y) x := by pjet [hv, nw]
  have d := jet_dir p (by ugrow [hr]) (by ugrow [hr])
  simp only [rotate, flip, LinearMap.comp_apply, LinearMap.coe_mk, AddHom.coe_mk]
  pjet [d,nw,hn]

/-! ## Flat phase and its gradient -/

@[expose] def planar (z : Z) (n : Y) := z 0 - dir n ⬝ᵥ sp z

section
variable {z : Z} {n : Y} {h : Half}

private lemma frame_bearing (h : Half) (z : Z) :
    sp z = (h.sign * ρ z) • bearing h z := by
  conv_lhs => rw [← put_s h z]
  rw [put, sp_tx]

private lemma planar_c (h : Half) (n : Y) (z : Z) :
    planar z n = z 0 - h.sign * ρ z * (dir n ⬝ᵥ bearing h z) := by
  rw [planar, frame_bearing h z, dotProduct_smul, smul_eq_mul]

private lemma planar_diff (hn : n ≠ 0) (z : Z) :
    DifferentiableAt ℝ (planar z) n ∧ ∀ a,
      fderiv ℝ (planar z) n a = -(fderiv ℝ dir n a ⬝ᵥ sp z) := by
  let L : Y →L[ℝ] ℝ := ((dotProductBilin ℝ ℝ).flip (sp z)).toContinuousLinearMap
  have D : HasFDerivAt (planar z) (-(L.comp (fderiv ℝ dir n))) n :=
    (L.hasFDerivAt.comp n (differentiableAt_dir hn).hasFDerivAt).const_sub (z 0)
  exact ⟨D.differentiableAt, fun a => by rw [D.fderiv]; rfl⟩

private lemma planar_gradient (hn : n ≠ 0) (h : Half) (z : Z) (a : Y) :
    fderiv ℝ (planar z) n a = -(h.sign * (rad n)⁻¹ * ρ z *
      ((a ⬝ᵥ bearing h z) - (dir n ⬝ᵥ a) * (dir n ⬝ᵥ bearing h z))) := by
  rw [(planar_diff hn z).2, fderiv_dir hn, frame_bearing h z,
    dotProduct_smul, smul_dotProduct, sub_dotProduct, smul_dotProduct]
  simp only [smul_eq_mul]; ring

lemma planar_station (hn : n ≠ 0) (hv : dir n = bearing h z) :
    planar z n = s h z ∧ fderiv ℝ (planar z) n = 0 := by
  have hd := rad_eq_one.mp (rad_dir hn)
  constructor
  · rw [planar_c h, ← hv, hd, mul_one, s]
  · ext a
    rw [planar_gradient hn h, ← hv, hd, dotProduct_comm a, mul_one,
      sub_self, mul_zero, neg_zero]; rfl

private lemma planar_lower (hn : n ≠ 0) (hd : 0 ≤ bearing h z ⬝ᵥ dir n) :
    rad (dir n - bearing h z) * ρ z ≤ 2 * rad n * ‖fderiv ℝ (planar z) n‖ := by
  have rn := rad_pos_iff.mpr hn
  have hv := rad_dir hn
  rcases (ρ_nonneg z).eq_or_lt with hz|hz
  · rw [← hz, mul_zero]; positivity
  have hw := rad_bearing h hz
  let a := dir n - bearing h z
  change rad a * _ ≤ _
  rcases (rad_nonneg a).eq_or_lt with ha|ha
  · rw [← ha, zero_mul]; positivity
  let D := fderiv ℝ (planar z) n
  let c := bearing h z ⬝ᵥ dir n
  have eq : 2 * rad n * D a = h.sign * ((1 + c) * (rad a * ρ z * rad a)) := by
    rw [show rad a * ρ z * rad a = rad a^2 * ρ z by ring]
    unfold D a c
    rw [planar_gradient hn h, angle_sq hv hw, sub_dotProduct, dotProduct_sub,
      rad_eq_one.mp hv, rad_eq_one.mp hw, dotProduct_comm (dir n)]
    field_simp
    ring
  refine le_of_mul_le_mul_right ?_ ha
  calc
    _ ≤ (1 + c) * (rad a * ρ z * rad a) :=
      le_mul_of_one_le_left (by positivity) (le_add_of_nonneg_right hd)
    _ ≤ |2 * rad n * D a| := by rw [eq, abs_mul, sign_abs, one_mul]; exact le_abs_self _
    _ ≤ _ := by
      rw [abs_mul, abs_of_pos (by positivity : 0 < 2 * rad n), mul_assoc (2 * rad n)]
      gcongr
      exact D.le_opNorm_of_le (norm_le_rad _)

private lemma planar_value (hn : n ≠ 0) (h : Half) (z : Z) :
    |s h z - planar z n| ≤ rad (dir n - bearing h z) * ρ z := by
  rw [s, planar_c h]
  have hv := rad_dir hn
  have he :
      z 0 - h.sign * ρ z - (z 0 - h.sign * ρ z * (dir n ⬝ᵥ bearing h z)) =
      -(h.sign * ((dir n ⬝ᵥ (dir n - bearing h z)) * ρ z)) := by
    rw [dotProduct_sub, rad_eq_one.mp hv]
    ring
  rw [he, abs_neg, abs_mul, sign_abs, one_mul, abs_mul,
    abs_of_nonneg (ρ_nonneg _)]
  apply mul_le_mul_of_nonneg_right _ (ρ_nonneg _)
  exact (abs_dotProduct_le _ _).trans (by rw [hv, one_mul])

end

/-! ## Stability of nondegeneracy -/

variable {r : Hy ℝ} {z : Hy Z} {u : Hy (Y → ℝ)} {n : Hy Y} {h : Hy Half}

/-- At one target, phase is infinitesimally close in ordinary jets to
flat on the annulus, relative to target size. -/
@[expose] def Nearly (r : Hy ℝ) (z : Hy Z) (u : Hy (Y → ℝ)) : Prop :=
  ∃ c : Budget, ∃ A : Hy ℝ, A ≺[c] R r z ∧
    ∀ n : Hy Y, rad n ≐ 1 → AllJetAt c A (fun m => u m - planar z m) n

/-- Exact angular stationarity on-axis. -/
@[expose] def Critical (w : Hy Y) (u : Hy (Y → ℝ)) : Prop :=
  ∀ a : Hy ℝ, a ≐ 1 → Ev (0 < a) → Ev (fderiv ℝ u (a • w) = 0)

private lemma perturb_eq {A : Hy ℝ} (hn : rad n ≐ 1)
    (hj : AllJetAt b A (fun m => u m - planar z m) n) :
    Ev (fderiv ℝ (fun m => u m - planar z m) n =
      fderiv ℝ u n - fderiv ℝ (planar z) n) := by
  have he : Ev (rad n ≠ 0) := by ugrow [hn]
  filter_upwards [he, (hj 1).cd] with i he hc
  have hp := (planar_diff (rad_eq_zero.not.mp he) z).1
  have hu : DifferentiableAt ℝ u n := by
    simpa only [sub_add_cancel] using (hc.differentiableAt (by simp)).fun_add hp
  exact fderiv_fun_sub hu hp

lemma ann_bounds (hn : rad n ≐ 1) :
    Ev (0 < rad n) ∧ ‖n‖ ≲ 1 := by
  have h : Ev (‖n‖ ≤ rad n) := .of_forall (norm_le_rad _)
  ugrow [h,hn]

lemma axis_dist (n w : Y) :
    rad (n - rad n • w) = rad n * rad (dir n - w) := by
  conv_lhs => arg 1; lhs; rw [← rad_smul_dir n]
  rw [← smul_sub, rad_smul, abs_of_nonneg (rad_nonneg _)]

lemma cap_segment {w m : Hy Y} (hn : rad n ≐ 1)
    (hd : Ev (rad (dir n - w) ≤ 1/2))
    (hm : Ev (m ∈ segment ℝ n (rad n • w))) :
    rad m ≐ 1 := by
  have h : Ev (rad n / 2 ≤ rad m ∧ rad m ≤ 2 * rad n) := by
    filter_upwards [hm,hd] with i hm hd
    obtain ⟨a,b,ha,hb,hab,hm⟩ := hm
    have eq : n - m = b • (n - rad n • w) := by
      rw [← hm, show a = 1 - b from eq_sub_of_add_eq hab, sub_smul, one_smul, smul_sub]; abel
    have hp := rad_nonneg n
    have h : rad (n - m) ≤ 1 * (rad n * (1/2)) := by
      rw [eq, rad_smul, abs_of_nonneg hb, axis_dist]
      exact mul_le_mul (by linarith) (mul_le_mul_of_nonneg_left hd hp)
        (mul_nonneg hp (rad_nonneg _)) zero_le_one
    have lo := rad_add_le (n - m) m
    have hi := rad_sub_le n (n - m)
    rw [sub_add_cancel] at lo
    rw [sub_sub_cancel] at hi
    constructor <;> linarith
  ugrow [h,hn,(ann_bounds hn).1]

private lemma chord_bound {F : Type} [NormedAddCommGroup F] [NormedSpace ℝ F]
    [CompleteSpace F] {m : Hy X} {p : Hy X} {A : Hy ℝ} {f : Hy (X → F)}
    (hf : ∀ q : Hy X, Ev (q ∈ segment ℝ m p) → AllJetAt b A f q) :
    ‖f m - f p‖ ≲[b] A * ‖m - p‖ := by
  have hc := (AllJetAt.chord hf).val
  have hd : Ev (∀ q ∈ segment ℝ m p, ContDiffAt ℝ 1 f q) :=
    ev_forall.mpr fun _ => ev_imp.mpr fun h => by simpa using (hf _ h 1).cd
  have h : Ev (‖f m - f p‖ ≤ ‖chord f (m,p)‖ * ‖m - p‖) :=
    hd.mono fun hd => by
      rw [← chord_apply_sub hd]; exact ContinuousLinearMap.le_opNorm ..
  ugrow [h,hc]

lemma Nearly.lower (hu : Nearly r z u) (hz : Ev (OnCone h r z))
    (hc : Critical (bearing h z) u) (hn : rad n ≐ 1)
    (hd : Ev (rad (dir n - bearing h z) ≤ 1/2)) :
    rad (dir n - bearing h z) * R r z ≲ ‖fderiv ℝ u n‖ := by
  obtain ⟨c, A, ha, hj⟩ := hu
  let p : Hy Y := fun [_] => rad n • bearing h z
  have hp : rad p ≐ 1 :=
    cap_segment hn hd (.of_forall (right_mem_segment ..))
  let D : Hy (Y → Y →L[ℝ] ℝ) := fun [_] => fderiv ℝ (fun m => u m - planar z m)
  have rn := (ann_bounds hn).1
  have zero : Ev (D p = 0) := by
    filter_upwards [hz,rn,hc _ hn rn,(ann_bounds hp).1,perturb_eq hp (hj p hp)]
      with i hz rn zero rp eq
    have he : dir p = bearing h z := by rw [dir_smul rn, dir_eq hz.unit]
    exact eq.trans <| sub_eq_zero.mpr <|
      zero.trans (planar_station (rad_pos_iff.mp rp) he).2.symm
  let θ : Hy ℝ := fun [_] => rad (dir n - bearing h z)
  have small : ‖D n - D p‖ ≺₀ θ * R r z := by
    have hb : ‖D n - D p‖ ≲[c] A * ‖n - p‖ :=
      chord_bound (fun q hq => (hj _ (cap_segment hn hd hq)).fderiv)
    have he : Ev (‖n - p‖ ≤ rad n * θ) :=
      .of_forall ((norm_le_rad _).trans (axis_dist ..).le)
    ugrow [ha,hb,he,hn]
  have h : Ev (0 ≤ θ * R r z ∧
      θ * R r z ≤ 3 * (2 * rad n * (‖fderiv ℝ u n‖ + ‖D n - D p‖))) := by
    filter_upwards [rn,hz,hd,zero,perturb_eq hn (hj n hn)] with i rn hz hd zero eq
    have ht : 0 ≤ θ := rad_nonneg _
    refine ⟨mul_nonneg ht (soft_nonneg ..), ?_⟩
    have nn := rad_pos_iff.mp rn
    have dd : 0 ≤ bearing h z ⬝ᵥ dir n := by
      have := mul_self_le_mul_self ht hd
      linarith [angle_sq (rad_dir nn) hz.unit]
    calc
      _ ≤ θ * (3 * ρ z) := mul_le_mul_of_nonneg_left hz.radial ht
      _ ≤ _ := by
        rw [mul_left_comm]
        gcongr 1
        apply (planar_lower nn dd).trans
        gcongr
        rw [zero, sub_zero, show D n = _ from eq]
        exact norm_le_norm_add_norm_sub _ _
  ugrow [hn,h,small]

lemma Nearly.localize (hu : Nearly r z u)
    (hc : ∀ h : Hy Half, Ev (OnCone h r z) → Critical (bearing h z) u)
    (hn : rad n ≐ 1)
    (hr : r ≺ R r z) (hv : u n ≺ R r z)
    (hd : ‖fderiv ℝ u n‖ ≺[b] R r z) :
    ∃ h : Hy Half, Ev (OnCone h r z) ∧ rad (dir n - bearing h z) ≺[b] 1 := by
  obtain ⟨c, A, ha, hj⟩ := hu
  have pv : planar z n ≺ R r z := by
    have h := (hj n hn).val
    simp only [Real.norm_eq_abs] at h
    ugrow [h,hv,ha]
  have pd : ‖fderiv ℝ (planar z) n‖ ≺ R r z := by
    have h : Ev (‖fderiv ℝ (planar z) n‖ ≤
        ‖fderiv ℝ u n‖ + ‖fderiv ℝ (fun m => u m - planar z m) n‖) :=
      (perturb_eq hn (hj n hn)).mono fun eq => by rw [eq]; exact norm_le_norm_add_norm_sub ..
    ugrow [h,(hj n hn).fderiv.val,ha,hd]
  obtain ⟨h, he⟩ : ∃ h : Hy Half, Ev (0 ≤ bearing h z ⬝ᵥ dir n) := by
    refine ev_exists.mp (?_ : Ev (∃ h : Half, 0 ≤ bearing h z ⬝ᵥ dir n))
    refine .of_forall ?_
    intro i
    rcases le_total 0 (bearing .future z ⬝ᵥ dir n) with g|g
    · exact ⟨_,g⟩
    · exact ⟨Half.future.op, by rw [bearing_op, neg_dotProduct]; exact neg_nonneg.mpr g⟩
  let θ : Hy ℝ := fun [_] => rad (dir n - bearing h z)
  have nn : Ev (n ≠ 0) := (ann_bounds hn).1.mono fun p => rad_pos_iff.mp p
  have ht : θ * ρ z ≺ R r z := by
    have hp : Ev (0 ≤ θ * ρ z ∧ θ * ρ z ≤ 2 * rad n * ‖fderiv ℝ (planar z) n‖) := by
      filter_upwards [nn,he] with i n' h'
      exact ⟨mul_nonneg (rad_nonneg _) (ρ_nonneg _), planar_lower n' h'⟩
    ugrow [hp,pd,hn]
  have hs : soft r (s h z) ≺ R r z := by
    have hp : Ev (|s h z - planar z n| ≤ θ * ρ z) := nn.mono fun g => planar_value g h z
    unfold soft
    ugrow [hr,hp,ht,pv]
  have hp : R r z ≲ ρ z := by
    have hp : Ev (0 ≤ R r z ∧ R r z ≤ 2 * soft r (s h z) + 2 * ρ z) :=
      .of_forall ⟨soft_nonneg ..,R_le_s ..⟩
    ugrow [hp,hs]
  have hz : Ev (OnCone h r z) := by
    have hρ : Ev (0 ≤ ρ z) := .of_forall (ρ_nonneg _)
    unfold OnCone
    ugrow [hs,hp,hρ]
  have hu : Nearly r z u := ⟨_,_,ha,hj⟩
  have hl := hu.lower hz (hc h hz) hn (by ugrow [hp,ht])
  exact ⟨h,hz,by ugrow [hl,hd]⟩

/-! ## Second-order gain at a moving critical direction -/

private lemma quadratic {M : Type} [NormedAddCommGroup M] [NormedSpace ℝ M]
    {x : Hy X} {p q : Hy (X → M)} {f : Hy (M → ℝ)} {c : Hy (X → ℝ)}
    {A T : Hy ℝ}
    (hp : AllJetAt b 1 p x)
    (hq : AllJetAt b 1 q x)
    (hd : AllJetAt b T (fun y => p y - q y) x)
    (hf : ∀ m : Hy M, Ev (m ∈ segment ℝ (p x) (q x)) → AllJetAt b A f m)
    (he : Ev (∀ᶠ y in 𝓝 x, DifferentiableAt ℝ f (q y) →
      f (q y) = c y ∧ fderiv ℝ f (q y) (p y - q y) = 0)) :
    AllJetAt b (A * T^2) (fun y => f (p y) - c y) x := by
  have delta : AllJetAt b T (fun y => (p y, q y) - (q y, q y)) x := by
    simp only [Prod.mk_sub_mk, sub_self]
    exact hd.prodMk .zero
  have j : AllJetAt b (A * T)
      (fun y => chord f (p y, q y) - chord f (q y, q y)) x := by
    apply delta.comp_sub (hp.prodMk hq) (hq.prodMk hq)
    intro z hz
    refine AllJetAt.chord (x := z.1) (y := z.2) ?_
    intro m hm
    apply hf
    filter_upwards [hz,hm] with i hz hm
    have k := convex_segment (𝕜 := ℝ) (p x) (q x)
    have l := (k.prod k).segment_subset
      ⟨left_mem_segment ..,right_mem_segment ..⟩ ⟨right_mem_segment ..,right_mem_segment ..⟩ hz
    exact k.segment_subset l.1 l.2 hm
  refine ((j.clm_apply hd).mono (by ugrow [])).congr ?_
  have hc : Ev (∀ m ∈ segment ℝ (p x) (q x), ContDiffAt ℝ 1 f m) :=
    ev_forall.mpr fun _ => ev_imp.mpr fun h => by simpa using (hf _ h 1).cd
  filter_upwards [he,hc,((hp.prodMk hq) 0).cd] with i he hc h
  have he := (h.snd.continuousAt.eventually
    (((hc _ (right_mem_segment ..)).eventually (by simp)).mono fun _ h =>
      h.differentiableAt one_ne_zero)).mp he
  filter_upwards [he,h.continuousAt.eventually (eventually_chord_apply_sub hc)] with y he h
  rw [sub_apply, h, chord_diag, he.1, he.2, sub_zero]

/-- Angular phase hypotheses, with a parameter plot in the target. -/
structure Carrier (b : Budget) (r : Hy ℝ) (z : Hy Z) (q : Hy (X → Z))
    (x : Hy X) (U : Hy (Y × X → ℝ)) : Prop where
  pos : Ev (0 < r)
  bounded : ‖x‖ ≲[b] 1
  center : Ev (q x = z)
  plot : AllJetAt b (R r z) q x
  jet (n : Hy Y) (hn : rad n ≐ 1) : AllJetAt b (R r z) U (n,x)
  nearly : Nearly r z (fun n => U (n,x))
  station {h : Hy Half} (hz : Ev (OnCone h r z))
    {a : Hy ℝ} (ha : a ≐ 1) (hp : Ev (0 < a)) :
    Ev (∀ᶠ y in 𝓝 x,
      U (a • bearing h (q y),y) = s h (q y) ∧
      fderiv ℝ (fun n => U (n,y)) (a • bearing h (q y)) = 0)

namespace Carrier

variable {x : Hy X} {q : Hy (X → Z)} {U : Hy (Y × X → ℝ)}

lemma critical (hu : Carrier b r z q x U) (hz : Ev (OnCone h r z)) :
    Critical (bearing h z) (fun n => U (n,x)) := by
  intro a ha hp
  filter_upwards [hu.station hz ha hp,hu.center] with i hs he
  rw [← he]; exact hs.self_of_nhds.2

lemma axis_jet (hu : Carrier b r z q x U) (hz : Ev (OnCone h r z)) :
    AllJetAt b 1 (fun y => bearing h (q y)) x :=
  plot_bearing hu.pos hz hu.center (by pjet [hu.plot])

lemma axis_center (hu : Carrier b r z q x U) (hz : Ev (OnCone h r z)) :
    Ev (rad (bearing h z) = 1 ∧ bearing h (q x) = bearing h z) := by
  filter_upwards [hz,hu.center] with i hz he
  exact ⟨hz.unit,congrArg _ he⟩

lemma axis_local (hu : Carrier b r z q x U) (hz : Ev (OnCone h r z)) :
    Ev (∀ᶠ y in 𝓝 x, rad (bearing h (q y)) = 1 ∧
      bearing h z + bearing h (q y) ≠ 0) := by
  filter_upwards [hz,hu.center,(hu.plot 0).cd,(hu.axis_jet hz 0).cd] with i hz he hp ha
  have ht := hp.continuousAt.eventually
    (show ∀ᶠ w in 𝓝 (q x), OnCone h r w from he.symm ▸ hz.eventually)
  have hn : bearing h z + bearing h (q x) ≠ 0 := by
    rw [he, Ne, ← rad_eq_zero, twice_rad hz.unit]; norm_num
  exact (ht.mono fun _ h => h.unit).and
    ((continuousAt_const.add ha.continuousAt).eventually_ne hn)

lemma rotated_self (hu : Carrier b r z q x U) (hz : Ev (OnCone h r z)) :
    Ev (∀ n, rotate (bearing h z) (bearing h (q x)) n = n) :=
  (hu.axis_center hz).mono fun h => by rw [h.2]; exact rotate_self h.1

/-- After rotating and factoring off the critical value, phase jet bound
with the angular variable tested on scale T (covering the offset from
stationary direction). -/
lemma cap (hu : Carrier b r z q x U) (hz : Ev (OnCone h r z))
    (hn : rad n ≐ 1) (hd : Ev (rad (dir n - bearing h z) ≤ 1/2))
    {T : Hy ℝ} (hl : rad (dir n - bearing h z) ≲[b] T) (ht : T ≲[b] 1) :
    AllJetAt b (R r z * T^2)
      (fun p : Y × X => U (rotate (bearing h z) (bearing h (q p.2)) (n + T • p.1),p.2) -
        s h (q p.2)) (0,x) := by
  let w : Hy Y := fun [_] => bearing h z
  let v : Hy (Y × X → Y) := fun [_] p => bearing h (q p.2)
  let m : Hy Y := fun [_] => rad n • w
  have P : AllJetAt b 1 (fun p : Y × X => p) (0,x) := .id (by simpa [Prod.norm_def] using hu.bounded)
  have Vj : AllJetAt b 1 v (0,x) := P.snd.comp_left (hu.axis_jet hz)
  have Vw : Ev (rad w = 1 ∧ v (0,x) = w) := hu.axis_center hz
  have Nj : AllJetAt b 1 (fun p : Y × X => n + T • p.1) (0,x) := by
    pjet [P.fst, ht, (ann_bounds hn).2]
  have hm : rad m ≐ 1 :=
    cap_segment hn hd (.of_forall (right_mem_segment ..))
  have Mj : AllJetAt b 1 (fun _ : Y × X => m) (0,x) :=
    .const (b.of_bound (ann_bounds hm).2)
  refine quadratic ((jet_rotate Vw Vj Nj).prodMk P.snd)
    ((jet_rotate Vw Vj Mj).prodMk P.snd) ?_ ?_ ?_
  · simp only [Prod.mk_sub_mk, sub_self]
    have he : Ev (‖n - m‖ ≤ rad n * rad (dir n - bearing h z)) :=
      .of_forall ((norm_le_rad _).trans (axis_dist ..).le)
    have sub : AllJetAt b T (fun p : Y × X => n - m + T • p.1) (0,x) := by
      pjet [P.fst,he,hl,hn]
    refine AllJetAt.prodMk ((jet_rotate Vw Vj sub).congr ?_) .zero
    refine .of_forall ?_
    intro i
    exact .of_forall fun p => by dsimp [w,v]; rw [← map_sub, add_sub_right_comm]
  · intro p hp
    have he : Ev (p.1 ∈ segment ℝ n m ∧ p.2 = x) := by
      filter_upwards [hp,hu.rotated_self hz] with i hp hr
      simp only [w, v, smul_zero, add_zero, hr] at hp
      exact ((convex_segment (𝕜 := ℝ) n m).prod (convex_singleton x)).segment_subset
        (x := (n,x)) (y := (m,x))
        ⟨left_mem_segment ..,rfl⟩ ⟨right_mem_segment ..,rfl⟩ hp
    exact (hu.jet p.1 (cap_segment hn hd (he.mono And.left))).congr_point
      (he.mono fun h => Prod.ext rfl h.2.symm)
  · filter_upwards [Vw,hu.axis_local hz,hu.station hz hn (ann_bounds hn).1]
      with i hw ha hs
    filter_upwards [continuousAt_snd.eventually (ha.and hs)] with p e
    have eq : rotate w (v p) m = rad n • bearing h (q p.2) := by
      unfold m
      rw [map_smul, rotate_to hw.1 e.1.1 e.1.2]
    rw [eq]
    intro d
    refine ⟨e.2.1, ?_⟩
    rw [Prod.mk_sub_mk, sub_self]
    have de := (d.hasFDerivAt.comp _ (f := fun y => (y,p.2))
      (hasFDerivAt_prodMk_left ..)).fderiv.symm.trans e.2.2
    exact DFunLike.congr_fun de
      (rotate w (v p) (n + T • p.1) - rad n • bearing h (q p.2))

end Carrier

variable {x : Hy X} {q : Hy (X → Z)}

lemma planar_carrier (hr : Ev (0 < r)) (hx : ‖x‖ ≲[b] 1)
    (he : Ev (q x = z)) (hq : AllJetAt b (R r z) q x) :
    Carrier b r z q x (fun p => planar (q p.2) p.1) := by
  refine ⟨hr,hx,he,hq,?_,?_,?_⟩
  · intro n hn
    have h : AllJetAt b 1 (fun p : Y × X => p) (n,x) :=
      .id ((AllJetAt.const (x := x) (b.of_bound (ann_bounds hn).2)).prodMk (.const hx)).val
    have dh := jet_dir h.fst (ann_bounds hn).1 (b.of_bound hn.2)
    unfold planar
    pjet [dh,h.snd.comp_left hq]
  · have rp := hr.mono fun p => R_pos p z
    refine ⟨b,0,by ugrow [rp],fun _ _ => AllJetAt.zero.congr ?_⟩
    exact he.mono fun h => .of_forall fun _ => by dsimp; rw [h,sub_self]
  · intro h hz a ha hp
    filter_upwards [hz,he,(hq 0).cd,hp] with i hz he c hp
    have hz : OnCone h r (q x) := he.symm ▸ hz
    filter_upwards [c.continuousAt.eventually hz.eventually] with y hy
    exact planar_station
      (rad_pos_iff.mp (by rw [rad_smul, hy.unit]; positivity))
      (by rw [dir_smul hp, dir_eq hy.unit])

/-! ## Interpolation from flat

To take advantage of phase closeness, we interpolate phase over an interval
of length T. The phase difference has an extra T factor in its jet bound.
Stationarity is preserved. After taking oscillatory integrals, compare the
endpoints.
-/

section

variable {M F : Type}
  [NormedAddCommGroup F] [NormedSpace ℝ F]

@[expose] def bridge (T : ℝ) (f g : M × X → F) (p : M × ℝ × X) :=
  f (p.1,p.2.2) + (p.2.1 / T) • (g (p.1,p.2.2) - f (p.1,p.2.2))

variable [NormedAddCommGroup M] [NormedSpace ℝ M]

lemma bridge_jet {A T t : Hy ℝ} {f g : Hy (M × X → F)} {m : Hy M}
    (hx : ‖x‖ ≲[b] 1) (hm : ‖m‖ ≲[b] 1) (ht : t ≲[b] 1)
    (hf : AllJetAt b A f (m,x))
    (hd : AllJetAt b (A * T) (fun p => g p - f p) (m,x)) :
    AllJetAt b A (bridge T f g) (m,t,x) := by
  have ht : ‖t‖ ≲[b] 1 := by ugrow [ht]
  have p : AllJetAt b 1 (fun y => y) (m,t,x) :=
    .id ((AllJetAt.const (x := x) hm).prodMk ((AllJetAt.const ht).prodMk (.const hx))).val
  have y := p.fst.prodMk p.snd.snd
  unfold bridge
  pjet [y.comp_left hf,y.comp_left hd,p.snd.fst]

end

namespace Carrier

variable {U : Hy (Y × X → ℝ)}

private lemma axis_diff (hu : Carrier b r z q x U) (hz : Ev (OnCone h r z))
    {a : Hy ℝ} (ha : a ≐ 1) (hp : Ev (0 < a)) :
    Ev (∀ᶠ y in 𝓝 x,
      HasFDerivAt (fun n => U (n,y)) (0 : Y →L[ℝ] ℝ) (a • bearing h (q y))) := by
  have hn : rad (a • bearing h (q x)) ≐ 1 := by
    have e : Ev (rad (a • bearing h (q x)) = |a|) :=
      (hu.axis_center hz).mono fun hv => by rw [rad_smul,hv.2,hv.1,mul_one]
    ugrow [e,ha]
  filter_upwards [hu.station hz ha hp,(hu.jet _ hn 1).cd,(hu.axis_jet hz 0).cd]
    with i hs hj hv
  filter_upwards [hs, ((hv.continuousAt.const_smul a).prodMk continuousAt_id).eventually
    (hj.eventually (by simp))] with y hs hj
  rw [← hs.2]
  exact ((hj.differentiableAt (by simp)).comp _ (f := fun n => (n,y))
    (hasFDerivAt_prodMk_left ..).differentiableAt).hasFDerivAt

lemma bridge_carrier (hu : Carrier b r z q x U)
    {T t : Hy ℝ} (hT : T ≲[b] 1) (ht : t ≲ T)
    (herr : ∀ n : Hy Y, rad n ≐ 1 →
      AllJetAt b (R r z * T) (fun p => U p - planar (q p.2) p.1) (n,x)) :
    Carrier b r z (fun p => q p.2) (t,x) (bridge T (fun p => planar (q p.2) p.1) U) := by
  have hb : ‖t‖ ≲[b] 1 := by ugrow [hT,ht]
  have P : AllJetAt b 1 (fun p => p) (t,x) :=
    .id ((AllJetAt.const (x := x) hb).prodMk (.const hu.bounded)).val
  have F := planar_carrier hu.pos hu.bounded hu.center hu.plot
  refine ⟨hu.pos,P.val,hu.center,P.snd.comp_left hu.plot,?_,?_,?_⟩
  · exact fun n hn => bridge_jet hu.bounded (b.of_bound (ann_bounds hn).2)
      (by ugrow [hb]) (F.jet n hn) (herr n hn)
  · obtain ⟨c,A,ha,hj⟩ := hu.nearly
    refine ⟨c,A,ha,fun n hn => ?_⟩
    have j : AllJetAt c A (fun m => (t / T) • (U (m,x) - planar z m)) n := by
      pjet [hj n hn,ht]
    exact j.congr (hu.center.mono fun he => .of_forall fun m => by simp [bridge,he])
  · intro h hz a ha hp
    filter_upwards [hu.station hz ha hp,F.station hz ha hp,
      hu.axis_diff hz ha hp,F.axis_diff hz ha hp] with i hs hs' hd hd'
    filter_upwards [continuousAt_snd.eventually (hs.and hs'),
      continuousAt_snd.eventually (hd.and hd')] with y hs hd
    constructor
    · rw [bridge]
      dsimp only
      rw [hs.1.1,hs.2.1,sub_self,smul_zero,add_zero]
    · have d := hd.2.add ((hd.1.sub hd.2).const_smul (y.1 / T))
      rw [sub_self,smul_zero,add_zero] at d
      exact d.fderiv

end Carrier

end
end

end OAI.MathematicalPhysics.VacuumCollapse.SmoothBranching.Rig.Pulse.WKB
