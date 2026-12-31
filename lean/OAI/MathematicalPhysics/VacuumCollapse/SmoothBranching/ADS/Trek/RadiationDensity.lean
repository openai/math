module

public import OAI.MathematicalPhysics.VacuumCollapse.SmoothBranching.ADS.Trek.Radiation.Window
import OAI.MathematicalPhysics.VacuumCollapse.SmoothBranching.RealLinear

/-!
# Radiation density

In the full slab case we also measure the density, at each angle.
After a linear change of variables we compare the radiation signals
over the retarded times common to the exit and launch readouts.
The sizes cost a loss times 1/(shifted retarded time), and the
difference is tiny to all orders in h. For the difference of squared
strengths we thus integrate like log (with just a loss on this range).
The extra late contribution for the launch readout is small by decay,
and the extra early contribution is small because of the quiet exterior.

This module concludes the radiation results on the leg.
-/

namespace OAI.MathematicalPhysics.VacuumCollapse.SmoothBranching.ADS.Trek

open scoped Extensions.Matrix

set_option autoImplicit false
set_option genSizeOf false
set_option genInjectivity false

sb_fix_matrix

@[expose] public section
noncomputable section

section

open Set Filter Ultra Past Align Exit
open Past.LR (t)
open Launch (bh)
open Layer (Window grade)
open scoped ContDiff Real Matrix Topology Matrix.Norms.Elementwise
open scoped FastInstances FastInstances.Elementwise

namespace Radiation
open SmoothBranching.Extensions
open scoped RealArith Ultra.Auction Ultra.JPrice

open MeasureTheory intervalIntegral

/-! ### Estimating integrals -/

lemma cmvt {f : ℝ → ℝ} {a b : ℝ} (hab : a ≤ b)
    (hf : ContinuousOn f (Icc a b)) (g g' : ℝ → ℝ)
    (hg : ∀ x ∈ Icc a b, HasDerivAt g (g' x) x) :
    ∃ x ∈ Icc a b, (g b - g a) * f x = (∫ y in a..b, f y) * g' x := by
  rcases hab.eq_or_lt with rfl | hlt
  · exact ⟨a, ⟨le_rfl, le_rfl⟩, by simp⟩
  have hc : ContinuousOn (fun x => ∫ y in a..x, f y) (Icc a b) :=
    (continuousOn_primitive (hf.integrableOn_Icc)).congr
      (fun x hx => integral_of_le hx.1)
  have hd : ∀ x ∈ Ioo a b, HasDerivAt (fun t => ∫ y in a..t, f y) (f x) x := by
    intro x hx
    have hs := Icc_mem_nhds hx.1 hx.2
    exact integral_hasDerivAt_right
      ((hf.mono (Icc_subset_Icc_right hx.2.le)).intervalIntegrable_of_Icc hx.1.le)
      ⟨_, hs, hf.integrableOn_Icc.1⟩ (hf.continuousAt hs)
  obtain ⟨x, hx, he⟩ := exists_ratio_hasDerivAt_eq_ratio_slope _ f hlt hc hd g g'
    (fun x hx => (hg x hx).continuousAt.continuousWithinAt)
    (fun x hx => hg x (Ioo_subset_Icc_self hx))
  rw [integral_same, sub_zero] at he
  exact ⟨x, Ioo_subset_Icc_self hx, he⟩

lemma log_sample {f : Hy (ℝ → ℝ)} {a b : Hy ℝ}
    (ha : Ev (0 < a)) (hab : Ev (a ≤ b)) (hf : Ev (ContinuousOn f (Icc a b))) :
    Ev (∃ x, x ∈ Icc a b ∧
      (∫ y in a..b, f y) = (Real.log b - Real.log a) * (x * f x)) := by
  filter_upwards [ha, hab, hf] with i ha hab hf
  obtain ⟨x, hx, he⟩ := cmvt hab hf Real.log (·⁻¹)
    (fun t ht => Real.hasDerivAt_log (ha.trans_le ht.1).ne')
  refine ⟨x, hx, ?_⟩
  rw [mul_comm x, ← mul_assoc, he, inv_mul_cancel_right₀ (ha.trans_le hx.1).ne']

lemma sample {f : Hy (ℝ → ℝ)} {a b : Hy ℝ}
    (hab : Ev (a ≤ b)) (hf : Ev (ContinuousOn f (Icc a b))) :
    Ev (∃ x, x ∈ Icc a b ∧ (∫ y in a..b, f y) = (b - a) * f x) := by
  filter_upwards [hab, hf] with i hab hf
  obtain ⟨x, hx, he⟩ := cmvt hab hf id (fun _ => 1) (fun t _ => hasDerivAt_id t)
  exact ⟨x, hx, by rw [mul_one] at he; exact he.symm⟩

/-! ### Screen estimates -/

lemma scrSq_smul (x : ℝ) (A : Mat 3 3) :
    scrSq (x • A) = x^2 * scrSq A := by
  simp only [scrSq, Matrix.smul_apply, smul_eq_mul, mul_pow, Finset.mul_sum]

lemma scrSq_step (A B : Mat 3 3) :
    |scrSq A - scrSq B| ≤ 9 * (‖A‖ + ‖B‖) * ‖A - B‖ := by
  have h (i j) : |A i j ^ 2 - B i j ^ 2| ≤ (‖A‖ + ‖B‖) * ‖A - B‖ := by
    rw [sq_sub_sq, abs_mul]
    have he (C : Mat 3 3) : |C i j| ≤ ‖C‖ := by
      rw [← Real.norm_eq_abs]
      exact Matrix.norm_entry_le_entrywise_sup_norm C
    exact mul_le_mul ((abs_add_le _ _).trans (add_le_add (he A) (he B)))
      (he (A-B)) (abs_nonneg _) (by positivity)
  simp only [scrSq, ← Finset.sum_sub_distrib]
  refine (Finset.abs_sum_le_sum_abs ..).trans ?_
  refine (Finset.sum_le_sum (fun i _ =>
    (Finset.abs_sum_le_sum_abs ..).trans (Finset.sum_le_sum (fun j _ => h i j)))).trans ?_
  simp only [Finset.sum_const, Finset.card_univ, Fintype.card_fin, nsmul_eq_mul,
    Nat.cast_ofNat]
  exact le_of_eq (by rarith)

lemma scrSq_size (A : Mat 3 3) : |scrSq A| ≤ 9 * ‖A‖ ^ 2 := by
  have e := scrSq_step A 0
  simpa [scrSq, sq, mul_assoc] using e

lemma continuous_scrSq : Continuous scrSq := by
  unfold scrSq
  fun_prop

lemma screen_size {θ : Hy (V 3)} (he : Ev (rad θ = 1)) (A : Hy (Mat 4 4)) :
    ‖scrTF θ A‖ ≲ ‖A‖ := by
  have h : Ev (‖θ‖ ≤ 1) := he.mono fun e => (norm_le_rad _).trans_eq e
  have h' : JetAt .base 0 ‖A‖
      (fun t : ℝ => scrTF (t • θ) (t • A)) 1 := by
    unfold scrTF scrProj
    ajprice [h]
  have e := h'.val
  simp only [one_smul] at e
  aprice [e]

lemma read_out {s x : ℝ} {θ : V 3} (he : rad θ = 1) (hx : x < s) (f : Rep) :
    readout f (outPt s x θ) =
      (s - x) • scrTF θ (pd 0 f (outPt s x θ)) := by
  rw [readout, r_outPt hx.le he, ang_outPt hx he]

lemma out_cont (s : ℝ) (θ : V 3) : Continuous (fun x => outPt s x θ) :=
  continuous_const.tx ((continuous_const.sub continuous_id').smul continuous_const)

lemma read_cont {s x : ℝ} {θ : V 3} (he : rad θ = 1) (hx : x < s)
    {f : Rep} (hf : ContDiffAt ℝ 2 f (outPt s x θ)) :
    ContinuousAt (fun y => readout f (outPt s y θ)) x := by
  have hd := (hf.pd 0 (m := 1) le_rfl).continuousAt
  apply ((continuousAt_const (y := s)).sub continuousAt_id |>.smul
    ((screen θ).continuous.continuousAt.comp
      (hd.comp (f := fun y => outPt s y θ) (out_cont s θ).continuousAt))).congr
  filter_upwards [gt_mem_nhds hx] with y hy using (read_out he hy _).symm

/-! ### Both measurements as integrals in shifted retarded time -/

variable [Request] [Design]

section
variable [Moment]

def last (b : Band) (R : ℝ) := R/20 + b.shift
def observation (b : Band) (s : ℝ) := s/m + b.shift
def low (b : Band) := -(r0/20)/m + b.shift
def high (b : Band) := (r0/20)/m + b.shift

def earlySignal (b : Band) (c : Cabin) (θ : V 3) (x : ℝ) :=
  received b c (outPt (start b c.R) x θ)

def pulse (b : Band) (f : Rep) (s : ℝ) (θ : V 3) (x : ℝ) :=
  let a := m * (x - b.shift)
  (s - a) • scrTF θ (pd 0 f (outPt s a θ))

lemma earlySignal_eq (b : Band) (c : Cabin) (θ : V 3) (x : ℝ) :
    earlySignal b c θ x = c.signal (outPt (2*c.R) (x - b.shift) θ) := by
  unfold earlySignal received
  congr 1
  apply LR.t_sp_ext
  · rw [LR.t, b.time_unshifted, t_outPt]
    change t (outPt _ _ _) - _ = _
    rw [t_outPt, start, add_sub_cancel_right]
  · rw [b.sp_unshifted, sp_outPt, sp_outPt, start, sub_sub_eq_add_sub]

lemma exit_density (b : Band) (c : Cabin) (θ : V 3) :
    c.density b θ = ∫ x in 1..last b c.R, scrSq (earlySignal b c θ x) := by
  simp only [earlySignal_eq]
  rw [integral_comp_sub_right (fun u => scrSq (c.signal (outPt (2*c.R) u θ))),
    last, add_sub_cancel_right, Band.shift, sub_sub_cancel]
  rfl

lemma launch_density (b : Band) (g fill : Rep) (s : ℝ) (θ : V 3) :
    Launch.launchDensity g fill s θ =
      ∫ x in low b..high b, scrSq (pulse b (g-fill) s θ x) := by
  let f (a : ℝ) := (s - a)^2 * scrSq (scrTF θ (pd 0 (g-fill) (outPt s a θ)))
  simp only [pulse, scrSq_smul]
  change (∫ a in -(r0/20)..r0/20, f a / m) =
    ∫ x in low b..high b, f (m * (x - b.shift))
  rw [integral_comp_sub_right (fun u => f (m*u)), integral_comp_mul_left f m_pos.ne',
    low, high, add_sub_cancel_right, add_sub_cancel_right,
    mul_div_cancel₀ _ m_pos.ne', mul_div_cancel₀ _ m_pos.ne',
    smul_eq_mul, intervalIntegral.integral_div, div_eq_inv_mul _ m]

/-! ### Physical and compact readings -/

lemma pd_scale (b : Band) (p : V 4) (hr : 0 < r p)
    (hs : r (rise b p) < π / 2) (f : Rep)
    (hd : DifferentiableAt ℝ (inCore b f) p) :
    m • pd 0 f (rise b p) =
      Real.cos (m * r p) ^ 2 • pd 0 (inCore b f) p := by
  let w (q : V 4) := Real.cos (r q) ^ 2
  let g := inCore b f ∘ sink b
  have e : f =ᶠ[𝓝 (rise b p)] w • g := by
    have hc : Continuous r := continuous_rad.comp continuous_sp
    filter_upwards [hc.continuousAt.eventually (gt_mem_nhds hs)] with q hq
    conv_lhs => rw [from_inCore b f hq, Canvas.factor, one_mul]
    rfl
  have hd' : DifferentiableAt ℝ (inCore b f) (sink b (rise b p)) := by rwa [sink_rise]
  have ds := (cd_sink (k := 1) b).differentiable one_ne_zero (rise b p)
  have dg : DifferentiableAt ℝ g (rise b p) := hd'.comp _ ds
  have hr' : 0 < r (rise b p) := by rw [r_rise]; exact mul_pos m_pos hr
  have hw := ((differentiableAt_rad (rad_pos_iff.mp hr')).cos.pow 2)
  have dw : DifferentiableAt ℝ w (rise b p) := hw.comp _ (differentiable_sp _)
  have ew : pd 0 w (rise b p) = 0 :=
    (pd_comp hw (differentiable_sp _)).trans (by rw [pd_sp, sp_single_zero, map_zero])
  have es : pd 0 (sink b) (rise b p) = m⁻¹ • Pi.single 0 1 := by
    unfold sink Band.shifted
    rw [pd_add_const]
    exact (pd_fun_const_smul (f := id) _).trans (by rw [pd_id])
  rw [e.pd_eq, pd_smul dw dg, ew, zero_smul, zero_add, smul_comm]
  unfold g w
  rw [pd_comp hd' ds, sink_rise, es, map_smul, smul_inv_smul₀ m_pos.ne', r_rise]
  rfl

def strength (f : Rep) (T : ℝ) (θ : V 3) (x : ℝ) :=
  Real.cos (m * (T - x)) ^ 2 • readout f (outPt T x θ)

lemma pulse_eq {b : Band} {s x : ℝ} {θ : V 3}
    (he : rad θ = 1) (hx : x < observation b s)
    (hs : m * (observation b s - x) < π/2)
    (f : Rep)
    (hd : DifferentiableAt ℝ (inCore b f) (outPt (observation b s) x θ)) :
    pulse b f s θ x = strength (inCore b f) (observation b s) θ x := by
  have et : m * (observation b s - b.shift) = s := by
    rw [observation, add_sub_cancel_right, mul_div_cancel₀ _ m_pos.ne']
  have eq : s - m * (x - b.shift) = (observation b s - x) * m := by rarith [et]
  have hr := r_outPt hx.le he
  have hp := pd_scale b _ (by rw [hr]; exact sub_pos.mpr hx) (by rwa [r_rise, hr]) f hd
  rw [rise_outPt, et, hr] at hp
  rw [strength, read_out he hx, smul_comm]
  change (s - _) • screen θ _ = _ • _ • screen θ _
  rw [eq, ← smul_smul, ← map_smul, hp, map_smul]

end

/-! ### Readings at one launch time and angle -/

variable [Scene] [Arenas]

structure Book where
  u : Use
  b : Band
  c : Hy Cabin
  z : Hy Rep
  s : Hy ℝ
  θ : Hy (V 3)
  full : b.full = true
  trip : Trip ∞ u b c (arena.ext u) z
  clock : Ev (|s - r0| ≤ r0/10)
  unit : Ev (rad θ = 1)

namespace Book
open scoped RealLinear

variable (d : Book)

section
variable [UIdx]

abbrev R := d.c.R
abbrev S := start d.b d.R
abbrev T := observation d.b d.s
abbrev L := low d.b
abbrev H := high d.b
abbrev W := last d.b d.R
abbrev fill := arena.orientedFill d.u

abbrev tail := inCore d.b d.z - inCore d.b d.fill
abbrev quiet := inCore d.b (arena.ext d.u) - inCore d.b d.fill

abbrev site (x : ℝ) := outPt d.T x d.θ

abbrev one := earlySignal d.b d.c d.θ
abbrev two := strength d.tail d.T d.θ

def first (x : ℝ) := scrSq (d.one x)
def second (x : ℝ) := scrSq (d.two x)

end

lemma radius : GoodR d.R := d.trip.ready.radius

variable [Sparse]

lemma times :
    Ev (d.S ≤ d.T ∧ m * d.T ≤ 2*r0 ∧
      -(d.T/10) ≤ d.L ∧ d.L ≤ 1 ∧ d.S ≤ d.H ∧ d.H ≤ d.T/10) := by
  have he : Ev (m * d.S ≤ r0/100 ∧ |m * d.b.shift| ≤ r0/100) := by
    aprice [m_start d.b d.radius, shift_small d.b, scales]
  filter_upwards [he, d.clock] with i hi ht
  have et : m * d.T = d.s + m * d.b.shift := by
    rw [T, observation, mul_add, mul_div_cancel₀ _ m_pos.ne']
  have eh : m * d.H = r0/20 + m * d.b.shift := by
    rw [H, high, mul_add, mul_div_cancel₀ _ m_pos.ne']
  have el : m * d.L = -(r0/20) + m * d.b.shift := by
    rw [L, low, mul_add, mul_div_cancel₀ _ m_pos.ne']
  refine ⟨?_, by rlinear [hi, ht, et], ?_, ?_, ?_, ?_⟩ <;>
    apply le_of_mul_le_mul_left _ m_pos
  · rlinear [hi, ht, et]
  · rw [mul_neg, ← mul_div_assoc]
    rlinear [hi, ht, et, el]
  · rlinear [hi, el, m_pos]
  · rlinear [hi, eh]
  · rw [← mul_div_assoc]
    rlinear [hi, ht, et, eh]

lemma window : Ev (1 ≤ d.W ∧ d.R/40 ≤ d.W ∧ d.W ≤ d.S/10 ∧ d.W ≤ d.H) := by
  have hw : Ev (d.W = d.R/20 + d.b.shift) := .of_forall rfl
  aprice [start_size d.b d.radius, d.radius.large, hw, d.times]

lemma mediumW : Medium d.W := by
  aprice [d.window, fresh_R d.radius, d.times, scales.1]

lemma medium : Medium d.T := by
  aprice [d.mediumW, d.window, d.times, scales.1]

lemma mediumH : Medium d.H := by
  aprice [d.mediumW, d.window, d.times, scales.1]

/-! ### A sample retarded time -/

variable {d} {x : Hy ℝ}

def Range (d : Book) (x : Hy ℝ) := Ev (d.L ≤ x ∧ x ≤ d.H)
def Both (d : Book) (x : Hy ℝ) := Ev (1 ≤ x ∧ x ≤ d.W)

lemma Both.range (hx : d.Both x) : d.Range x := by
  unfold Range
  unfold Both at hx
  filter_upwards [hx, d.times, d.window] with i hi ht hw
  rlinear [hi, ht, hw]

namespace Range

variable (hx : d.Range x)

include hx

omit [Sparse] in
lemma bounds : Ev (d.L ≤ x ∧ x ≤ d.H) := hx

lemma lt : Ev (x < d.T) := by
  aprice [hx.bounds, d.times, d.medium]

lemma info :
    Ev (t (d.site x) = d.T ∧ ret (d.site x) = x ∧ r (d.site x) = d.T - x) := by
  filter_upwards [hx.lt, d.unit] with i hi he
  exact ⟨t_outPt .., ret_outPt hi.le he, r_outPt hi.le he⟩

lemma ann : Ev (0.8 * d.T ≤ r (d.site x) ∧ r (d.site x) ≤ 2*d.T ∧
    m * (d.T - x) < π/2) := by
  aprice [hx.info, d.times, hx.bounds, scales, Real.pi_pos]

lemma here : Ev (Here d.b d.R (d.site x)) := by
  have e : Ev (d.S ≤ t (d.site x) ∧ t (d.site x) ≤ 5*r0/m) := by
    filter_upwards [hx.info, d.times] with i hi ht
    rw [hi.1, le_div_iff₀' m_pos]
    exact ⟨ht.1, ht.2.1.trans (by rlinear [r0_pos])⟩
  exact e.mono fun h => ⟨h.1, h.2, .inl d.full⟩

lemma early (he : Ev (x ≤ 1)) : Ev (d.tail =ᶠ[𝓝 (d.site x)] d.quiet) := by
  filter_upwards [d.trip.agree, hx.here, hx.info, hx.ann, he] with i ha hh hi hr he
  have h := ha _ hh (by
    change 1 * r _ ≤ _
    rw [one_mul, r_rise, hi.2.2]
    exact hr.2.2.le) (by rw [hi.2.1]; exact he.trans (by norm_num))
  filter_upwards [((rise_cont d.b).tendsto (d.site x)).eventually h] with q hq
  dsimp only [tail, quiet, Pi.sub_apply, inCore, Function.comp_apply, Canvas.phys]
  rw [hq]

lemma late (he : Ev (1 ≤ x)) : Ev (Here d.b d.R (d.site x) ∧ 1 ≤ ret (d.site x)) :=
  hx.here.and ((hx.info.and he).mono fun h => h.1.2.1.symm ▸ h.2)

lemma lateJet (he : Ev (1 ≤ x)) : CJ bh 2 (t (d.site x))⁻¹ d.tail (d.site x) :=
  (d.trip.estimates (hx.late he) (by decide)).fill

lemma lateGood (he : Ev (1 ≤ x)) : LR.Good (d.site x) :=
  good_of_one ((hx.late he).mono fun h => h.2)

section
variable [Compass]

lemma quietData :
    Ev (ContDiffAt ℝ ∞ d.quiet (d.site x)) ∧
      ‖pd 0 d.quiet (d.site x)‖ ≲[bh] d.T⁻¹ ^ 2 := by
  obtain ⟨hc, hb⟩ := Compass.quiet d.b d.u (d.site x) (by
    filter_upwards [hx.here, hx.info, hx.ann, d.medium.2] with i hh hi ha ht
    exact ⟨hi.1.symm ▸ ht.1, hh.hi, hi.1.symm ▸ (show _ ∈ Icc _ _ from ⟨ha.1, ha.2.1⟩)⟩)
    (by aprice [hx.info, d.medium])
  exact ⟨hc.mono (fun h => h.1.sub h.2), hb.trans (by aprice [hx.info])⟩

lemma tailCd : Ev (ContDiffAt ℝ 2 d.tail (d.site x)) := by
  rcases ev_or.mp (.of_forall (le_total x 1)) with he | he
  · filter_upwards [hx.quietData.1, hx.early he] with i hc he
    exact (hc.congr_of_eventuallyEq he).of_le (by decide)
  · exact (hx.lateJet he).reg (hx.lateGood he)

lemma pulse_two : Ev (pulse d.b (d.z - d.fill) d.s d.θ x = d.two x) := by
  filter_upwards [hx.tailCd, hx.lt, hx.ann, d.unit] with i hc hi ha hu
  rw [pulse_eq hu hi ha.2.2, inCore_sub]
  rw [inCore_sub]
  exact hc.differentiableAt (by decide)

lemma second_cont : Ev (ContinuousAt d.second x) := by
  filter_upwards [hx.tailCd, hx.lt, d.unit] with i hc hi hu
  have hp : ContinuousAt d.two x :=
    (show ContinuousAt (fun y => Real.cos (m * (d.T - y)) ^ 2) x from by fun_prop).smul
      (read_cont hu hi hc)
  exact continuous_scrSq.continuousAt.comp hp

end

lemma read_size (f : Hy Rep) :
    ‖readout f (d.site x)‖ ≲ d.T * ‖pd 0 f (d.site x)‖ := by
  have e : Ev (‖readout f (d.site x)‖ =
      |d.T - x| * ‖scrTF d.θ (pd 0 f (d.site x))‖) := by
    filter_upwards [d.unit, hx.lt] with i hu hi
    rw [site, read_out hu hi, norm_smul, Real.norm_eq_abs]
  aprice [e, screen_size d.unit (pd 0 f (d.site x)), hx.ann, hx.info, d.medium]

lemma quiet_read [Compass] : ‖readout d.quiet (d.site x)‖ ≲[bh] d.T⁻¹ := by
  aprice [hx.read_size d.quiet, hx.quietData.2, d.medium]

lemma early_read [Compass] (he : Ev (x ≤ 1)) :
    ‖readout d.tail (d.site x)‖ ≲[bh] d.T⁻¹ := by
  have e : Ev (‖readout d.tail (d.site x)‖ = ‖readout d.quiet (d.site x)‖) :=
    (hx.early he).mono fun h => by rw [readout, h.pd_eq]; rfl
  aprice [e, hx.quiet_read]

lemma late_read (he : Ev (1 ≤ x)) :
    ‖readout d.tail (d.site x)‖ ≲[bh] x⁻¹ := by
  have hg := hx.lateGood he
  aprice [hx.read_size d.tail, hx.info, costs hg, ((hx.lateJet he).pd hg 0).val hg]

omit hx [Sparse] in
lemma two_size (d : Book) (x : Hy ℝ) :
    ‖d.two x‖ ≲ ‖readout d.tail (d.site x)‖ := by
  have e : Ev (‖d.two x‖ ≤ ‖readout d.tail (d.site x)‖) := by
    apply Eventually.of_forall; intro i
    rw [two, strength, norm_smul, site]
    apply mul_le_of_le_one_left (norm_nonneg _)
    rw [norm_pow, Real.norm_eq_abs]
    exact pow_le_one₀ (abs_nonneg _) (Real.abs_cos_le_one _)
  aprice [e]

lemma late_two (he : Ev (1 ≤ x)) :
    ‖d.two x‖ ≲[bh] x⁻¹ := by aprice [two_size d x, hx.late_read he]

omit hx [Sparse] in
lemma sq (d : Book) (x : Hy ℝ) :
    Ev (|d.second x| ≤ 9 * ‖d.two x‖ ^ 2) := .of_forall (scrSq_size _)

lemma late_second (he : Ev (1 ≤ x)) :
    d.second x ≲[bh] x⁻¹ ^ 2 := by
  aprice [sq d x, hx.late_two he]

lemma early_second [Compass] (he : Ev (x ≤ 1)) :
    d.second x ≲[bh] d.T⁻¹ ^ 2 := by
  aprice [sq d x, two_size d x, hx.early_read he]

lemma cosine (he : Ev (1 ≤ x)) :
    ‖d.two x - readout d.tail (d.site x)‖ ≺[bh] 1 := by
  have e : Ev (‖d.two x - readout d.tail (d.site x)‖ ≤
      |m * (d.T-x)|^2 * ‖readout d.tail (d.site x)‖) := by
    apply Eventually.of_forall
    intro i
    have h (a : ℝ) (A : Mat 3 3) : a • A - A = (a - 1) • A := by rw [sub_smul, one_smul]
    rw [two, strength, site, h, norm_smul, Real.norm_eq_abs]
    apply mul_le_mul_of_nonneg_right _ (norm_nonneg _)
    suffices ∀ y : ℝ, |Real.cos y ^ 2 - 1| ≤ |y| ^ 2 from this _
    intro y
    rw [show Real.cos y ^ 2 - 1 = -(Real.sin y ^ 2) by rarith [Real.sin_sq_add_cos_sq y],
      abs_neg, abs_pow]
    exact pow_le_pow_left₀ (abs_nonneg _) Real.abs_sin_le_abs _
  aprice [e, hx.late_read he, he, hx.lt, d.medium.brief]

end Range

namespace Both

variable (hx : d.Both x)
include hx

omit [Sparse] in
lemma bounds : Ev (1 ≤ x ∧ x ≤ d.W) := hx

omit [Sparse] in
lemma lo : Ev (1 ≤ x) := hx.bounds.mono fun h => h.1

lemma zone : Zone ∞ d.u d.b d.c (arena.ext d.u) d.z (d.site x) := by
  refine ⟨d.trip, hx.range.late hx.lo, ?_⟩
  filter_upwards [hx.range.info, hx.bounds, d.window] with i hi he hw
  rw [hi.2.1]
  exact he.2.trans hw.2.2.1

lemma eq : Ev (anchor d.S (d.site x) = outPt d.S x d.θ) := by
  filter_upwards [d.unit, hx.range.lt] with i hu hi
  rw [anchor, site, ret_outPt hi.le hu, ang_outPt hi hu]

variable [Compass]

/-- The exit reading in the common range. -/
lemma first_data :
    Ev (ContinuousAt d.first x) ∧ ‖d.one x‖ ≲[bh] x⁻¹ := by
  have hz := hx.zone.anchorPt
  have hj := hz.receivedJet (k := 0) (by decide) (Zone.anchorTime ..)
  have e : Ev (‖d.one x‖ = ‖received d.b d.c (anchor d.S (d.site x))‖) :=
    hx.eq.mono fun hi => by rw [hi]; rfl
  constructor
  · filter_upwards [hj.reg hz.good, hx.eq] with i hi he
    rw [he] at hi
    have h : ContinuousAt d.one x :=
      hi.continuousAt.comp (f := fun y => outPt d.S y d.θ) (out_cont _ _).continuousAt
    exact continuous_scrSq.continuousAt.comp h
  · aprice [e, hj.val hz.good, hx.zone.anchorRet, hx.range.info]

lemma close :
    ‖d.two x - d.one x‖ ≺[bh] 1 := by
  have e : Ev (‖d.two x - d.one x‖ ≤
      ‖d.two x - readout d.tail (d.site x)‖ +
      (‖(readout (diff d.u d.b d.z) -
        received d.b d.c ∘ anchor d.S) (d.site x)‖ +
        ‖readout d.quiet (d.site x)‖)) := by
    filter_upwards [hx.zone.cd, hx.range.quietData.1, hx.eq] with i hd hq he
    refine (norm_sub_le_norm_sub_add_norm_sub _ _ _).trans (add_le_add le_rfl ?_)
    have et : d.tail = diff d.u d.b d.z + d.quiet := by
      rw [tail, diff, quiet, sub_add_sub_cancel]
    rw [read_add (hd.differentiableAt (by decide)) (hq.differentiableAt (by decide))
      (EventuallyEq.of_eq et), add_sub_right_comm, Pi.sub_apply, Function.comp_apply, he]
    exact norm_add_le _ _
  obtain ⟨a, ha, hl⟩ := tiny (hx.zone.reception (k := 0) (by decide))
  aprice [ha.val hx.zone.good, hl, e, hx.range.cosine hx.lo, hx.range.quiet_read, d.medium]

lemma difference : x * (d.second x - d.first x) ≺[bh] 1 := by
  have e : Ev (|d.second x - d.first x| ≤
      9 * (‖d.two x‖ + ‖d.one x‖) * ‖d.two x - d.one x‖) :=
    .of_forall (scrSq_step ..)
  aprice [e, hx.close, hx.first_data.2, hx.range.late_two hx.lo, hx.lo]

end Both

/-! ### Comparison of the densities -/

def area (f : ℝ → ℝ) (a b : ℝ) := ∫ x in a..b, f x

variable (d) [Compass]

lemma c_first : Ev (ContinuousOn d.first (Icc 1 d.W)) :=
  ev_forall.mpr fun x => ev_imp.mpr fun hx =>
    (Both.first_data (d := d) (x := x) hx).1.mono fun h => h.continuousWithinAt

lemma c_second : Ev (ContinuousOn d.second (Icc d.L d.H)) :=
  ev_forall.mpr fun x => ev_imp.mpr fun hx =>
    (Range.second_cont (d := d) (x := x) hx).mono fun h => h.continuousWithinAt

omit [Compass] in
lemma order : Ev (d.L ≤ 1 ∧ 1 ≤ d.W ∧ d.W ≤ d.H) :=
  (d.times.and d.window).mono fun h => ⟨h.1.2.2.2.1, h.2.1, h.2.2.2.2⟩

lemma read :
    Ev (Launch.launchDensity d.z d.fill d.s d.θ =
      area d.second d.L 1 + area d.second 1 d.W + area d.second d.W d.H ∧
      d.c.density d.b d.θ = area d.first 1 d.W) := by
  have e : Ev (∀ x ∈ Icc d.L d.H, pulse d.b (d.z - d.fill) d.s d.θ x = d.two x) :=
    ev_forall.mpr fun x => ev_imp.mpr fun hx => Range.pulse_two (d := d) (x := x) hx
  filter_upwards [e, d.c_second, d.order] with i hi hc ho
  refine ⟨?_, exit_density ..⟩
  obtain ⟨hl, hw, hh⟩ := ho
  have ok {a b} (ha : d.L ≤ a) (hab : a ≤ b) (hb : b ≤ d.H) :
      IntervalIntegrable d.second volume a b :=
    (hc.mono (Icc_subset_Icc ha hb)).intervalIntegrable_of_Icc hab
  unfold area
  rw [launch_density d.b, integral_add_adjacent_intervals
      (ok le_rfl hl (hw.trans hh)) (ok hl hw hh),
    integral_add_adjacent_intervals (ok le_rfl (hl.trans hw) hh)
      (ok (hl.trans hw) hh le_rfl)]
  apply intervalIntegral.integral_congr
  rw [uIcc_of_le (hl.trans (hw.trans hh))]
  exact fun x hx => congrArg scrSq (hi x hx)

lemma tiny_low : area d.second d.L 1 ≺[bh] 1 := by
  have hc : Ev (ContinuousOn d.second (Icc d.L 1)) :=
    (d.c_second.and d.order).mono fun h => h.1.mono (Icc_subset_Icc_right (h.2.2.1.trans h.2.2.2))
  obtain ⟨x, h⟩ := ev_exists.mp (sample (d.order.mono fun h => h.1) hc)
  have hx : d.Range x :=
    (h.and d.order).mono fun h => ⟨h.1.1.1, h.1.1.2.trans (h.2.2.1.trans h.2.2.2)⟩
  have he := hx.early_second (h.mono fun h => h.1.2)
  unfold area
  aprice [h.mono (fun h => h.2), he, d.medium, d.times]

lemma tiny_high : area d.second d.W d.H ≺[bh] 1 := by
  have hc : Ev (ContinuousOn d.second (Icc d.W d.H)) :=
    (d.c_second.and d.order).mono fun h => h.1.mono (Icc_subset_Icc_left (h.2.1.trans h.2.2.1))
  obtain ⟨x, h⟩ := ev_exists.mp (log_sample (d.mediumW.2.mono fun h => h.1)
    (d.order.mono fun h => h.2.2) hc)
  have hx : d.Range x :=
    (h.and d.order).mono fun h => ⟨(h.2.1.trans h.2.2.1).trans h.1.1.1, h.1.1.2⟩
  have he := hx.late_second ((h.and d.order).mono fun h => h.2.2.1.trans h.1.1.1)
  unfold area
  aprice [h.mono (fun h => h.2), h.mono (fun h => h.1.1), he, d.mediumW,
    d.mediumW.log.2, d.mediumH.log.2]

lemma c_mid : Ev (ContinuousOn d.second (Icc 1 d.W)) :=
  (d.c_second.and d.order).mono fun h => h.1.mono (Icc_subset_Icc h.2.1 h.2.2.2)

lemma size_mid : area d.second 1 d.W ≲[bh] 1 := by
  obtain ⟨x, h⟩ := ev_exists.mp (log_sample (.of_forall zero_lt_one)
    (d.order.mono fun h => h.2.1) d.c_mid)
  have hx : d.Both x := h.mono fun h => h.1
  unfold area
  aprice [h.mono (fun h => h.2), d.mediumW.log.2, hx.lo, hx.range.late_second hx.lo]

lemma tiny_mid : area d.second 1 d.W - area d.first 1 d.W ≺[bh] 1 := by
  have ho : Ev (1 ≤ d.W) := d.order.mono fun h => h.2.1
  have hc : Ev (ContinuousOn (d.second - d.first) (Icc 1 d.W)) :=
    (d.c_mid.and d.c_first).mono fun h => h.1.sub h.2
  obtain ⟨x, h⟩ := ev_exists.mp (log_sample (.of_forall zero_lt_one) ho hc)
  have hx : d.Both x := h.mono fun h => h.1
  have he : Ev (area d.second 1 d.W - area d.first 1 d.W =
      Real.log d.W * (x * (d.second x - d.first x))) := by
    filter_upwards [h, ho, d.c_mid, d.c_first] with i hi ho h2 h1
    have eq := hi.2
    rw [Real.log_one, sub_zero] at eq
    unfold area
    rw [← intervalIntegral.integral_sub (h2.intervalIntegrable_of_Icc ho)
      (h1.intervalIntegrable_of_Icc ho)]
    exact eq
  aprice [he, d.mediumW.log.2, hx.difference]

theorem size : Launch.launchDensity d.z d.fill d.s d.θ ≲[bh] 1 := by
  aprice [d.read, d.tiny_low, d.tiny_high, d.size_mid]

theorem transfer (n : ℕ) :
    Launch.launchDensity d.z d.fill d.s d.θ - d.c.density d.b d.θ ≲ h^n := by
  have he : Ev (Launch.launchDensity d.z d.fill d.s d.θ - d.c.density d.b d.θ =
      area d.second d.L 1 + (area d.second 1 d.W - area d.first 1 d.W) +
        area d.second d.W d.H) :=
    d.read.mono fun h => by rw [h.1, h.2, add_sub_right_comm, add_sub_assoc]
  have h : Launch.launchDensity d.z d.fill d.s d.θ - d.c.density d.b d.θ ≺[bh] 1 := by
    aprice [he, d.tiny_low, d.tiny_high, d.tiny_mid]
  aprice [h, loss]

end Book

theorem density [Sparse] [Compass] {u : Use} {b : Band} {c : Hy Cabin} {z : Hy Rep}
    (hf : b.full = true) (ht : Trip ∞ u b c (arena.ext u) z) :
    Density b c (arena.orientedFill u) z where
  size s θ h := Book.size ⟨u, b, c, z, s, θ, hf, ht, h.mono fun h => h.1, h.mono fun h => h.2⟩
  transfer s θ n h :=
    Book.transfer ⟨u, b, c, z, s, θ, hf, ht, h.mono fun h => h.1, h.mono fun h => h.2⟩ n

end Radiation

theorem provideRadiation [Request] [Design] [Scene] [Sparse] [Arenas] [Compass] :
    RadiationAPI where
  calibrate hk ht hB hw hwin he :=
    Radiation.legEnd ⟨hk, ht, hB, hw, hwin.1, hwin.2.1, hwin.2.2, he⟩
  density := Radiation.density

end

scoped[OAI.MathematicalPhysics.VacuumCollapse.SmoothBranching.Assembly.Main] attribute [instance] SmoothBranching.ADS.Trek.provideRadiation

end
end

end OAI.MathematicalPhysics.VacuumCollapse.SmoothBranching.ADS.Trek
