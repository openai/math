module

public import OAI.MathematicalPhysics.VacuumCollapse.BlackHoleFormation.Backdrop.Delay.Base
public import OAI.MathematicalPhysics.VacuumCollapse.SmoothBranching.LorConeSpeed
import OAI.MathematicalPhysics.VacuumCollapse.BlackHoleFormation.Kerr.Model.PlusSchwarz
import OAI.MathematicalPhysics.VacuumCollapse.SmoothBranching.VIKerrPlusCone
import OAI.MathematicalPhysics.VacuumCollapse.SmoothBranching.ManFilterTools
import OAI.MathematicalPhysics.VacuumCollapse.SmoothBranching.RealArith

/-!
# Global cone estimates
-/

namespace OAI.MathematicalPhysics.VacuumCollapse.BlackHoleFormation.Backdrop.Delay

set_option autoImplicit false
@[expose] public section
noncomputable section

open SmoothBranching SmoothBranching.Extensions
open scoped VacuumCollapse.Extensions.Matrix SmoothBranching.RealArith

open Kerr Optics _root_.Set _root_.Filter
open scoped _root_.ContDiff _root_.Matrix Matrix.Norms.Elementwise Topology
open scoped SmoothBranching.FastInstances SmoothBranching.FastInstances.Elementwise SmoothBranching.FastInstances.Normed
sb_fix_matrix

/-!
## Maximal gap-opening speed and its limits
-/

section

abbrev dt : V 4 := Pi.single 0 1

/-- Maximum rate of increase of gap, per time. -/
def rise (d : Backdrop) (z : V 4) :=
  -minSpeed (d.cyl.g z) dt (d.h.cov z)

/-- Discrepancy in angular velocity from the horizon generators
(for the light direction giving maximum rate of increase of gap). -/
def offset (d : Backdrop) (z : V 4) :=
  rad (d.h.turn d.cyl.g z - d.turns (z 0, ang z))

variable {C : ℝ}

lemma sp_covX {z} (hz : x z < 2) : sp (covX z) ≠ 0 := by
  rw [covX_eq hz, sp_tx, neg_ne_zero]
  exact rad_pos_iff.mp ((rad_ang hz).symm ▸ one_pos)

namespace Setup

variable {d : Backdrop} {z : V 4} (hd : Setup d C)
include hd

lemma data (hz : z ∈ screen) : SpeedData (d.cyl.g z) dt (d.h.cov z) := by
  apply (hd.sliced hz).speedData_of_dot (tx_zero 0 (ang z))
  rw [Height.cov_outward (xlt hz) ((hd.h_cd hz.1 _).differentiableAt one_ne_zero)]
  rarith

lemma rate (hz : z ∈ screen) (ht : z ∈ Height.tube) :
    |rise d z - κ d (z 0) * d.h.gap z| ≤
      C * (|d.h.gap z| + d.m.env (z 0)) * |d.h.gap z| := by
  rw [rise, ← (hd.data hz).minVel_dot, Height.cov_dot, neg_neg, d.cyl_g_eq (tube_pos ht)]
  exact hd.horizon.gap_rate ht

lemma offset_le (ht : z ∈ Height.tube) : offset d z ≤ 2*C * |d.h.gap z| := by
  rw [mul_assoc, offset, Height.turn, Height.light, d.cyl_g_eq (tube_pos ht)]
  exact (rad_le_twice _).trans (mul_le_mul_of_nonneg_left (hd.horizon.turn_gap ht) zero_le_two)

end Setup

namespace Spot
variable {ι : Type} {u : Ultrafilter ι} {d : ι → Backdrop} {z : ι → V 4} {Z : V 4}
variable (s : Spot u C d z Z)
include s

lemma sliced : Sliced (Model.g 0 Z) := Model.sliced_g zero_small (band s.mem)

lemma data : SpeedData (Model.g 0 Z) dt (covX Z) :=
  s.sliced.speedData (sp_covX s.lt)

lemma rise_lim :
    Tendsto (fun i => rise (d i) (z i)) u (𝓝 (-minSpeed (Model.g 0 Z) dt (covX Z))) :=
  (s.g_lim.minSpeed tendsto_const_nhds s.cov_lim s.sliced.speedMetric).neg

lemma offset_lim : ∃ b, Tendsto (fun i => offset (d i) (z i)) u (𝓝 b) :=
  ⟨_, (continuous_rad.tendsto _).comp
    ((clm_lim s.dang_lim (s.g_lim.minVel tendsto_const_nhds s.cov_lim s.data)).sub s.turns_lim)⟩

end Spot
end

/-!
## Uniform cone estimates

The gap-opening direction has sharp speed bounds (with integrable
error to first order outside, close to the horizon). Its angular
velocity differs from the generator field by order gap. For other
causal directions a loss at least quadratic in the angular discrepancy
is available via spacelike coercivity. Global constants follow by
compactness.
-/

section

/-- Envelopes for the gap-maximizing null direction. -/
structure Estimates (d : Backdrop) (C A : ℝ) (z : V 4) : Prop where
  inside : d.h.gap z ≤ 0 → A * rise d z ≤ d.h.gap z
  outside : 0 ≤ d.h.gap z →
    rise d z ≤ (κ d (z 0) + C * d.m.env (z 0)) * d.h.gap z + A * (d.h.gap z)^2
  offset_le : offset d z ≤ A * |d.h.gap z|

variable {C : ℝ}

private lemma near {d : Backdrop} {z : V 4} (hd : Setup d C) (hz : z ∈ screen)
    (ht : z ∈ Height.tube) (hg : C * |d.h.gap z| ≤ 1/100)
    {A : ℝ} (ha : 10 ≤ A) (ha' : 2*C ≤ A) : Estimates d C A z := by
  have h := (abs_le.mp (hd.rate hz ht)).2
  refine ⟨fun hr => ?_, fun hr => ?_, (hd.offset_le ht).trans
    (mul_le_mul_of_nonneg_right ha' (abs_nonneg _))⟩
  · rw [abs_of_nonpos hr] at hg h
    have h' : rise d z ≤ d.h.gap z / 10 := by
      rarith [h, hr, hg * hr, hd.Cenv (z 0) * hr, (hd.κ_bounds (z 0)).1 * hr]
    rarith [h' * (show 0 < A by rarith [ha]), ha * hr]
  · rw [abs_of_nonneg hr] at h
    rarith [h, (show C ≤ A by rarith [ha', hd.Cpos]) * sq_nonneg (d.h.gap z)]

variable {ι : Type} {u : Ultrafilter ι}

private lemma ample {A f g : ι → ℝ} {a b : ℝ}
    (hA : Tendsto A u atTop) (hf : Tendsto f u (𝓝 a)) (hg : Tendsto g u (𝓝 b)) (hb : 0 < b) :
    ∀ᶠ i in u, f i ≤ A i * g i := by
  obtain ⟨c, hc⟩ := exists_gt a
  filter_upwards [hf.eventually (ge_mem_nhds hc),
    (hA.atTop_mul_pos hb hg).eventually (eventually_ge_atTop c)] with i hi hi'
  exact le_trans hi hi'

variable {d : ι → Backdrop} {z : ι → V 4} {Z : V 4} {A : ι → ℝ}

private lemma estimates_lim (s : Spot u C d z Z) (hA : Tendsto A u atTop) :
    ∀ᶠ i in u, Estimates (d i) C (A i) (z i) := by
  by_cases h : 1/2 - x Z = 0
  · have g := s.gap_lim
    rw [h] at g
    filter_upwards [s.setup, s.dom, g.eventually (ge_mem_nhds (by rarith : (0:ℝ) < 1/10000000)),
      (g.abs.const_mul C).eventually (ge_mem_nhds (by rw [abs_zero]; rarith : C*|0| < 1/100)),
      hA.eventually (eventually_ge_atTop 10), hA.eventually (eventually_ge_atTop (2*C))]
      with i hd hz ht hg h₁ h₂
    exact near hd hz (hd.tube hz ht) hg h₁ h₂
  obtain ⟨b, off⟩ := s.offset_lim
  have ho := ample hA off s.gap_lim.abs (abs_pos.mpr h)
  rcases lt_or_gt_of_ne h with hi|he
  · have pos := s.sliced.temporal_iff_minSpeed.mp
      (Model.schwarz_temporal (band s.mem) (sub_neg.mp hi))
    filter_upwards [ho, ample hA s.gap_lim.neg s.rise_lim.neg (by rwa [neg_neg]),
      s.gap_lim.eventually (gt_mem_nhds hi)] with i h₁ h₂ hg
    exact ⟨fun _ => by rarith [h₂], fun hn => (not_le.mpr hg hn).elim, h₁⟩
  · filter_upwards [ho, s.setup, ample hA s.rise_lim (s.gap_lim.pow 2) (sq_pos_of_pos he),
      s.gap_lim.eventually (lt_mem_nhds he)] with i h₁ hd h₂ hg
    refine ⟨fun hn => (hg.not_ge hn).elim, fun _ => ?_, h₁⟩
    rarith [h₂, hg, (hd.κ_bounds (z i 0)).1 * hg, hd.Cpos * hd.env0 (z i 0) * hg]

/-! ### Coercivity -/

/-- Angular discrepancy cost. -/
def Loss (d : Backdrop) (A : ℝ) (z : V 4) : Prop :=
  ∀ v, d.cyl.lor.causal z v → v 0 = 1 →
    rad (fderiv ℝ ang z v - d.h.turn d.cyl.g z)^2 ≤
      A * (rise d z - fderiv ℝ d.h.gap z v)

private def Coercive (d : Backdrop) (A : ℝ) (z w : V 4) : Prop :=
  2 * rad (fderiv ℝ ang z w)^2 ≤ A *
    (√(speedDisc (d.cyl.g z) dt (d.h.cov z)) * bil (d.cyl.g z) w w)

private lemma loss {d : Backdrop} {A : ℝ} {z : V 4} (hd : Setup d C) (hz : z ∈ screen)
    (hA : 0 < A)
    (h : ∀ w : V 4, w 0 = 0 → rad w = 1 → Coercive d A z w) :
    Loss d A z := by
  have all (w : V 4) (hw : w 0 = 0) : Coercive d A z w := by
    unfold Coercive
    obtain rfl|hne := eq_or_ne w 0
    · rw [map_zero, rad_zero, bil_zero_left]
      rarith
    have hz' : dir w 0 = 0 := by rw [dir, Pi.smul_apply, hw, smul_zero]
    have c := h (dir w) hz' (rad_dir hne)
    unfold Coercive at c
    rw [← rad_smul_dir w, map_smul, rad_smul, abs_of_nonneg (rad_nonneg w), bil_smul_smul]
    rarith [c * sq_nonneg (rad w)]
  intro v hv ht
  have data := hd.data hz
  rw [Height.turn, Height.light, ← map_sub, rise, ← neg_neg (fderiv ℝ d.h.gap z v),
    ← Height.cov_dot, neg_sub_neg]
  have c := all (v - minVel (d.cyl.g z) dt (d.h.cov z))
    (by rw [Pi.sub_apply, ht, data.minVel_zero, sub_self])
  have h' := data.bil_diff_le ((hd.sliced hz).causal_iff.mp hv).1
    ((single_one_dotProduct ..).trans ht)
  unfold Coercive at c
  rarith [c, h' * hA]

private lemma loss_lim (s : Spot u C d z Z) (hA : Tendsto A u atTop) :
    ∀ᶠ i in u, Loss (d i) (A i) (z i) := by
  have h : ∀ᶠ i in u, ∀ w : V 4, w 0 = 0 → rad w = 1 → Coercive (d i) (A i) (z i) w := by
    refine ev_all fun w => Ultrafilter.eventually_imp.mpr fun ht =>
      Ultrafilter.eventually_imp.mpr fun hw => ?_
    obtain ⟨v, hv, tv⟩ := compact_lim (isCompact_rad_eq 1) hw
    have hv₀ := isClosed_eq (continuous_apply (0 : Fin 4)) continuous_const |>.mem_of_tendsto tv ht
    have hp := s.sliced.bil_pos hv₀ (rad_pos_iff.mp (hv.symm ▸ one_pos))
    exact ample hA ((((continuous_rad.tendsto _).comp (clm_lim s.dang_lim tv)).pow 2).const_mul 2)
      ((s.g_lim.speedDisc tendsto_const_nhds s.cov_lim s.sliced.det_ne).sqrt.mul
        (s.g_lim.bil tv tv))
      (mul_pos (Real.sqrt_pos.mpr s.data.disc_pos) hp)
  filter_upwards [s.setup, s.dom, hA.eventually (eventually_gt_atTop 0), h] with i hd hz ha hi
  exact loss hd hz ha hi

lemma Ready.cone (r : Ready C) :
    ∃ A > 0, ∀ᶠ d in general, ∀ z ∈ screen, Estimates d C A z ∧ Loss d A z := by
  refine bd_ultra fun u hA hd => ev_all fun z => Ultrafilter.eventually_imp.mpr fun hz => ?_
  obtain ⟨Z, s⟩ := r.spot hd hz
  exact (estimates_lim s hA).and (loss_lim s hA)

end

/-!
## Global gap and angular rate inequalities
-/

section

/-- Error from the horizon angular velocity field. -/
def miss (d : Backdrop) (z v : V 4) :=
  rad (fderiv ℝ ang z v - d.turns (z 0, ang z))

structure Rate (d : Backdrop) (C B : ℝ) : Prop extends Setup d C where
  Bpos : 0 < B
  inner {z v} (s : Step d z v) (hg : d.h.gap z ≤ 0) :
    fderiv ℝ d.h.gap z v ≤ d.h.gap z / B
  outer {z v} (s : Step d z v) (hg : 0 ≤ d.h.gap z) :
    (miss d z v)^2 ≤
      B * ((κ d (z 0) + C * d.m.env (z 0)) * d.h.gap z
        + B * (d.h.gap z)^2 - fderiv ℝ d.h.gap z v)

lemma miss_nonneg (d : Backdrop) (z v : V 4) : 0 ≤ miss d z v := rad_nonneg _

variable {C A : ℝ} {d : Backdrop}

private lemma triangle_sq (u v w : V 3) :
    rad (u-w)^2 ≤ 2 * rad (u-v)^2 + 2 * rad (v-w)^2 := by
  have h := rad_add_le (u-v) (v-w)
  rw [sub_add_sub_cancel] at h
  refine (pow_le_pow_left₀ (rad_nonneg _) h 2).trans ?_
  rarith [sq_nonneg (rad (u-v) - rad (v-w))]

private lemma of_estimates (hd : Setup d C) (ha : 0 < A)
    (h : ∀ z ∈ screen, Estimates d C A z ∧ Loss d A z) :
    Rate d C (2*A) where
  toSetup := hd
  Bpos := by rarith [ha]
  inner {z v} s hg := by
    rw [le_div_iff₀ (by rarith [ha])]
    have loss := (sq_nonneg _).trans ((h _ s.mem).2 v s.causal s.unit)
    rarith [loss, (h _ s.mem).1.inside hg, hg]
  outer {z v} s hg := by
    obtain ⟨e, l⟩ := h _ s.mem
    unfold miss
    refine (triangle_sq _ (d.h.turn d.cyl.g z) _).trans ?_
    have off := pow_le_pow_left₀ (show 0 ≤ offset d z from rad_nonneg _) e.offset_le 2
    rw [offset, abs_of_nonneg hg] at off
    rarith [off, l v s.causal s.unit, e.outside hg * ha]

lemma Ready.rate (r : Ready C) : ∃ B > 0, ∀ᶠ d in general, Rate d C B := by
  obtain ⟨A, ha, h⟩ := r.cone
  exact ⟨2*A, by rarith [ha], r.setup.mp (h.mono fun _ e hd => of_estimates hd ha e)⟩

end

/-!
## Inward speed near null infinity

The inward speed in x is particularly delicate because the model
value is of order x squared. Use the estimate in `Settles` directly
on the squared length of dx. It suffices to have an error of order x
with integrable coefficient.
-/

section

def Collar (d : Backdrop) (δ : ℝ) : Prop :=
  ∀ z ∈ screen, x z ∈ Ioc 0 δ → ∃ v, Step d z v ∧
    x z^2/4 - d.m.env (z 0) * x z ≤ fderiv ℝ x z v

private def factor (g : Mat 4 4) (p : V 4) :=
  bil g⁻¹ dt p + √(speedDisc g dt (-p))

private lemma factorize {g : Mat 4 4} (h : Sliced g) (p : V 4) :
    bil g⁻¹ p p = maxSpeed g dt p * factor g p := by
  rw [maxSpeed, factor, ← bil_neg_neg g⁻¹ p p, h.speedMetric.bil_eq_minSpeed_mul,
    bil_neg_right]
  rarith

private lemma speed_eq (g : V 4 → Mat 4 4) (z : V 4) :
    speedX g z = bil (g z)⁻¹ (covX z) (covX z) :=
  (covX_dot ..).symm

open Kerr.Model in
private lemma model_le {z p : V 4} (hz : z ∈ screen) (hp : ‖p‖ < 1/100)
    (hx : x z ≤ 1/100) : 3/4 * x z^2 ≤ speedX (Model.g p) z := by
  rw [speed_eq, g_xx hp (band hz), Model.P, le_div_iff₀ (q_pos ..)]
  have d : 3/4 * q p z ≤ Model.D p (x z) := by
    rw [Model.D, A_eq (xlt hz), ← rad_sq]
    rarith [one_le_q p z, (mass_mem hp).2 * hz.2.1, hx,
      sq_nonneg (x z) * sq_nonneg (rad (v p z))]
  rarith [d * sq_nonneg (x z)]

variable {C : ℝ}

private lemma inward {d : Backdrop} (hd : Setup d C) {z} (hz : z ∈ screen)
    (hp : 0 < x z) (hx : x z ≤ 1/100)
    (hf : factor (d.cyl.g z) (covX z) ∈ Icc 1 3) :
    ∃ v, Step d z v ∧ x z^2/4 - d.m.env (z 0)*x z ≤ fderiv ℝ x z v := by
  have hs := hd.sliced hz
  have data := hs.speedData (p := -(covX z)) (by rw [sp_neg]; exact neg_ne_zero.mpr (sp_covX (xlt hz)))
  refine ⟨_, ⟨hz, data.minVel_slice_causal, data.minVel_zero⟩, ?_⟩
  have e := data.minVel_dot
  rw [neg_dotProduct, covX_dot, neg_eq_iff_eq_neg] at e
  rw [e]
  change _ ≤ maxSpeed _ dt (covX z)
  apply le_of_mul_le_mul_right _ (zero_lt_one.trans_le hf.1)
  have err := (abs_le.mp (hd.settles.inward z (mem_cylinder (d := d) hz hp))).1
  rw [speed_eq, ← d.cyl_g_eq hp, factorize hs] at err
  rarith [err, model_le hz (hd.path (z 0)) hx, hf.2 * sq_nonneg (x z),
    hf.1 * hd.env0 (z 0) * hp]

open Kerr.Model in
private lemma scri {Z : V 4} (h : Z ∈ screen) (hx : x Z = 0) :
    factor (Model.g 0 Z) (covX Z) = 2 := by
  have xz : bil (Model.g 0 Z)⁻¹ (covX Z) (covX Z) = 0 := by
    rw [g_xx zero_small (band h), P_zero, hx, q_zero]
    rarith
  have t : bil (Model.g 0 Z)⁻¹ dt (covX Z) = 1 := by
    rw [g_tx zero_small (band h), hx, s_far _ (by rarith), P_zero, A_zero, q_zero]
    rarith
  rw [factor, speedDisc, bil_neg_neg, xz, mul_zero, sub_zero, bil_neg_left,
    bil_comm (symm_g 0 Z).inv (covX Z) dt, t, neg_sq, one_pow, Real.sqrt_one]
  rarith

lemma Ready.collar (r : Ready C) :
    ∀ᶠ δ in 𝓝[>] 0, ∀ᶠ d in general, Collar d δ := by
  have h : ∀ᶠ i in 𝓝[>] (0:ℝ) ×ˢ general, Collar i.2 i.1 := by
    refine ev_ultra fun u hu => ev_all fun z => Ultrafilter.eventually_imp.mpr fun hz =>
      Ultrafilter.eventually_imp.mpr fun hx => ?_
    obtain ⟨Z, s⟩ := r.spot (tendsto_snd.mono_left hu) hz
    have xz : x Z = 0 :=
      le_antisymm (le_of_tendsto_of_tendsto s.x_lim
        ((tendsto_fst.mono_left hu).mono_right nhdsWithin_le_nhds) (hx.mono fun _ h => h.2))
        s.mem.2.1
    have f : Tendsto (fun i : ℝ × Backdrop => factor (i.2.cyl.g (z i)) (covX (z i))) u (𝓝 2) := by
      rw [← scri s.mem xz]
      exact ((s.g_lim.matrix_inv s.sliced.det_ne).bil tendsto_const_nhds s.covX_lim).add
        (s.g_lim.speedDisc tendsto_const_nhds s.covX_lim.neg s.sliced.det_ne).sqrt
    filter_upwards [s.setup, hz, hx,
      s.x_lim.eventually (ge_mem_nhds (by rarith [xz] : x Z < 1/100)),
      f.eventually (Icc_mem_nhds (by rarith : (1:ℝ) < 2) (by rarith : (2:ℝ) < 3))]
      with i hd hi hp hl hf
    exact inward hd hi hp.1 hl hf
  exact h.curry

end

end
end

end OAI.MathematicalPhysics.VacuumCollapse.BlackHoleFormation.Backdrop.Delay
