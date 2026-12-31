module

public import OAI.MathematicalPhysics.VacuumCollapse.SmoothBranching.ADS.Action.Strip.Basic
import OAI.MathematicalPhysics.VacuumCollapse.SmoothBranching.ReflectCommonEmptyFrame
import OAI.MathematicalPhysics.VacuumCollapse.SmoothBranching.CEFEPolynomial
public import OAI.MathematicalPhysics.VacuumCollapse.SmoothBranching.UltraNear
public import Mathlib.MeasureTheory.Measure.Haar.Unique
public import OAI.MathematicalPhysics.VacuumCollapse.SmoothBranching.Ultra.SatBound
public import OAI.MathematicalPhysics.VacuumCollapse.SmoothBranching.ADS.Action.APIStageCost
public import OAI.MathematicalPhysics.VacuumCollapse.SmoothBranching.ADS.RM.CapsLocalGeo
public import OAI.MathematicalPhysics.VacuumCollapse.SmoothBranching.ADS.Action.Strip.Ribbon
public import Mathlib.MeasureTheory.Group.Integral
public import OAI.MathematicalPhysics.VacuumCollapse.SmoothBranching.ADS.Front.Plate.APIScreenCalibration
public import OAI.MathematicalPhysics.VacuumCollapse.SmoothBranching.ADS.Seed.APIFoam
public import OAI.MathematicalPhysics.VacuumCollapse.SmoothBranching.ADS.Soft.CapsRainEar
public import OAI.MathematicalPhysics.VacuumCollapse.SmoothBranching.ADS.Years.PastRootPrice
public import OAI.MathematicalPhysics.VacuumCollapse.SmoothBranching.UltraJetIntegral

/-!
# Smooth windows and reading the probe

Following ADS Y. The pulse density is the physical angular energy
`rho`, smoothly averaged in the calibration strip. Its odd part thus
gives the probe quite accurately. Before the first pulse we use an
extra window, with `rho` itself through creation and then the same
averaged density. We also give some timing, cutoff and gluing details
for this construction.

The angular reading has good derivatives. For this, follow the
slightly shifted physical pulse sheet inside the radius integral,
keeping the angular variable fixed:
* `Slice`: the sharpened cost of `Strip.Ribbon` applies to the paper
  at offset `u`. Work at the width-scale in that offset, unit scale
  in time and angle. Also pay for the smoother part of the paper.
* `charge_jet`: take the quadratic, normalized screen reading, still
  at a fixed offset. This includes smooth weights (localized to
  the band about the launching radius).
* Differentiate in time and angle; the estimate integrates in `u`.

See `Gloss`, `spray`, `drip`, `probe`; we work up to losses given by
the relevant budgets. Use a smooth temporal average for the final
density, and take the indicator scale according to the reference pulse.
-/

namespace OAI.MathematicalPhysics.VacuumCollapse.SmoothBranching.ADS.Front.Plate

set_option autoImplicit false
set_option genSizeOf false
set_option genInjectivity false

@[expose] public section
noncomputable section

section
open scoped Extensions.Matrix PolyFamily Ultra.Auction

open Ultra Years Micro Action Soft RM Filter MeasureTheory Set
open scoped ContDiff Topology Real FastInstances Years.TimePrice

variable [Request] [Design]

attribute [scoped price_def] r0 r1 r2

/-! ## Losses -/

section

omit [Request] [Design] in
private theorem pays {v a : Hy ℝ} (hv : Huge 0 v)
    (h : ∀ e : ℝ, 0 < e → Ev (|a| ≤ v ^ e)) :
    a ≲[Budget.subpow 0 v] 1 := by
  refine (Budget.bound_one _).mpr (hv.subpow_ok_iff.mpr fun e he pe => ?_)
  obtain ⟨k, hk⟩ := std_zero_iff.mp he
  have pk : 0 < k := by price [pe, hk]
  exact ((h k pk).and hk).mono fun z => z.2.symm ▸ z.1

variable [Scene] [sp : Sparse]
include sp

omit sp in
theorem huge_d : Huge 0 d⁻¹ := by
  intro x hx
  obtain ⟨k, hk⟩ := std_zero_iff.mp hx
  price [hk]

theorem huge_h : Huge 0 h⁻¹ := huge_d.mono (by price [])
theorem huge_M : Huge 0 M⁻¹ := huge_d.mono (by price [])
theorem huge_m : Huge 0 m⁻¹ := huge_d.mono (by price [])

theorem swallowed : m ≺[faint] 1 := by price [huge_m.one_strict]
theorem air : r2 ≐[puff] 1 := by
  have w : r2⁻¹ ≲[puff] 1 := pays huge_M (fun k hk => by price [hk])
  price [w]

theorem passage : M ≐[faint] 1 := by
  have w : M⁻¹ ≲[faint] 1 := pays huge_m (fun k hk => by price [hk])
  price [w]

theorem mist_faint : mist ≤ faint :=
  (huge_M.poly_le_iff (Budget.subpow_powers ..)).mpr (by price [passage])

theorem puff_faint : puff ≤ faint :=
  (Budget.subpow_le_poly ..).trans mist_faint

end

/-! ## Probe scale -/

section

open Launch Align Seed Wave.WStable

variable [Scene]

@[instance_reducible] def indicator [Soap] : Indicator where
  scaleReading := bias / 4 * fluorScale

attribute [local instance] indicator

variable [sp : Sparse] [Dial] [Paint] [Arenas] [Flotilla] [Soap] [fo : Foam]
include sp fo

theorem fluor : Ev (h ≤ fluorScale ∧ fluorScale ≤ 1) := by
  price [huge_h.one_strict, Foam.strength, Foam.weak, Foam.pos]

theorem lamp : IndicatorOK := by
  have z : bias / 4 * fluorScale ≐[puff] 1 := by price [bias_pos, fluor, air]
  exact ⟨z.1, z.2⟩

end

/-! ## Timing the windows -/

section
open Action.Strip
variable [Moment]

/-- Reading times. -/
def strip := Icc (time (-20)) (time 4)

/-- Smaller interval. -/
def overlap := Icc (time 1) (time 2)

theorem overlap_subset : overlap ⊆ strip :=
  Icc_subset_Icc (time_mono.monotone (by norm_num)) (time_mono.monotone (by norm_num))

theorem strip_near {t : ℝ} (ht : t ∈ strip) : |t - r0| ≤ 20 * r2 := by
  obtain ⟨hl, hu⟩ := ht
  unfold time at *
  exact abs_le.mpr ⟨by linarith only [hl], by linarith only [hu, r2_pos]⟩

/-- Launch timing facts. -/
structure Short : Prop where
  small : r0 < 0.00000001
  width : 2000 * r2 < r0

theorem Short.near (h : Short) {t : ℝ} (ht : t ∈ strip) : |t - r0| < r0 / 100 :=
  (strip_near ht).trans_lt (by linarith only [h.width])

theorem Short.pos (h : Short) {t : ℝ} (ht : t ∈ strip) : 0 < t := by
  linarith only [(abs_lt.mp (h.near ht)).1, r0_pos]

theorem Short.lt (h : Short) {t : ℝ} (ht : t ∈ strip) : t < 0.0000001 := by
  linarith only [(abs_lt.mp (h.near ht)).2, h.small]

end

theorem short [Scene] [Sparse] : Ev Short :=
  have z : Ev (r0 < 0.00000001 ∧ 2000 * r2 < r0) := by price []
  z.mono fun h => ⟨h.1, h.2⟩

section Kernel
omit [Request] [Design]

/-- Ramp derivative, also used to mollify. -/
def grain (l t : ℝ) := l⁻¹ * Ramp.root (t / l) ^ 2

variable {l t : ℝ}

theorem grain_nonneg (hl : 0 < l) (t : ℝ) : 0 ≤ grain l t :=
  mul_nonneg (inv_nonneg.mpr hl.le) (sq_nonneg _)

theorem grain_smooth (l : ℝ) : ContDiff ℝ ∞ (grain l) :=
  contDiff_const.mul ((Ramp.root_smooth.comp (contDiff_id.div_const _)).pow _)

theorem grain_supp (hl : 0 < l) (h : grain l t ≠ 0) : t ∈ Icc 0 l := by
  by_contra! ht
  rw [Set.mem_Icc, not_and_or, not_le, not_le] at ht
  apply h
  rw [grain, Ramp.root_zero (ht.imp (fun h => div_nonpos_of_nonpos_of_nonneg h.le hl.le)
    (fun h => (one_le_div hl).mpr h.le))]
  simp

theorem grain_total (hl : 0 < l) : ∫ t, grain l t = 1 := by
  have hd (t : ℝ) : HasDerivAt (fun s => Ramp.step (s / l)) (grain l t) t := by
    rw [grain, mul_comm, ← one_div]
    exact (Ramp.step_deriv _).comp t (h := fun s : ℝ => s / l) ((hasDerivAt_id t).div_const l)
  rw [← setIntegral_eq_integral_of_forall_compl_eq_zero
    (fun t ht => not_ne_iff.mp (mt (grain_supp hl) ht)),
    integral_Icc_eq_integral_Ioc, ← intervalIntegral.integral_of_le hl.le,
    intervalIntegral.integral_eq_sub_of_hasDerivAt (fun t _ => hd t)
      ((grain_smooth l).continuous.intervalIntegrable _ _)]
  simp [hl.ne', Ramp.step_one, Ramp.step_zero]

end Kernel

section
variable [Moment]

theorem lerp_supp {t : ℝ} (h : lerp t ≠ 0) : t ∈ overlap := by
  obtain ⟨hl, hu⟩ := grain_supp r2_pos (t := t - Strip.time 1) h
  refine ⟨sub_nonneg.mp hl, ?_⟩
  unfold Strip.time at *
  linarith only [hu]

theorem lerp_smooth : ContDiff ℝ ∞ lerp :=
  (grain_smooth r2).comp (contDiff_id.sub contDiff_const)

theorem lerp_nonneg (t : ℝ) : 0 ≤ lerp t := grain_nonneg r2_pos _

theorem lerp_total : ∫ t, lerp t = 1 :=
  (integral_sub_right_eq_self (grain r2) (Strip.time 1)).trans (grain_total r2_pos)

theorem lerp_int : Integrable lerp volume :=
  lerp_smooth.continuous.integrable_of_hasCompactSupport
    (HasCompactSupport.of_support_subset_isCompact isCompact_Icc fun _ => lerp_supp)

end

/-! ## Probe -/

section

open Launch Align Seed Wave.WStable
attribute [local instance] indicator

variable [Scene] [sp : Sparse] [Dial] [Paint] [Arenas] [Flotilla] [Soap] [fo : Foam]
  [Fleet] [Decks] [ref : DeckRef] [Strip.Seed] [Stage] [cal : Calibration]
  [Voyage] [Shot]

private def refDensity [UIdx] (t : ℝ) (n : V 3) :=
  launchDensity (flagshipZ control.2.2.1) arena.fill t n

include sp fo ref cal

private theorem read_point (hc : Ev (control ∈ controlSet)) (hf : target = flagship)
    (he : Ev (control.1 = 1)) (k : ℝ) :
    Ev (∀ t ∈ overlap, ∀ n : V 3, rad n = 1 →
      |(rho t n - rho t (-n)) / 2 - scaleReading * palette.mix control.2.2.1 (n 2 / belt)| ≤
        d ^ k * |scaleReading|) := by
  refine ev_forall.mpr fun t => ev_imp.mpr fun ht => ev_forall.mpr fun n => ev_imp.mpr fun hn => ?_
  have domain (j : Hy (V 3)) (hj : Ev (rad j = 1)) :
      Ev (‖control.2.2.1‖ ≤ 1 ∧ |t - r0| ≤ r0 / 10 ∧ rad j = 1) := by
    filter_upwards [hc, ht, hj, short] with i hi ht hj hs
    have v := hi.2
    simp only [Metric.mem_closedBall, dist_zero_right, Prod.norm_def, max_le_iff] at v
    exact ⟨v.2.1, (hs.near (overlap_subset ht)).le.trans (by linarith only [r0_pos]), hj⟩
  have calErr (j : Hy (V 3)) (hj : Ev (rad j = 1)) :
      rho t j - bias / 4 * refDensity t j ≺ d ^ k * fluorScale := by
    have hf₀ : refDensity t j ≲ 1 := Foam.bound (domain j hj)
    have g : Ev (|rho t j - bias / 4 * refDensity t j| ≤ Real.sqrt r0 * (1 + refDensity t j)) := by
      filter_upwards [Calibration.close hc, DeckRef.density hf, hc, he, ht, hj] with i g eq hi h1 ht hj
      have u := g t ht j hj
      have d₀ := (strip_near (overlap_subset ht)).trans
        (mul_le_mul_of_nonneg_right (by norm_num : (20:ℝ) ≤ 100) r2_pos.le)
      rw [eq _ hi h1 t d₀ j hj] at u
      exact u
    price [hf₀, g, fluor]
  have sig : (refDensity t n - refDensity t (-n)) / 2 -
      fluorScale * palette.mix control.2.2.1 (n 2 / belt) ≺[Budget.poly 0 d⁻¹] fluorScale :=
    Foam.signal (domain n hn)
  have p : d ^ k ≐[Budget.poly 0 d⁻¹] 1 := by price [huge_d.same_poly]
  change Ev (|(rho t n - rho t (-n)) / 2 -
    bias / 4 * fluorScale * palette.mix control.2.2.1 (n 2 / belt)| ≤
    d ^ k * |bias / 4 * fluorScale|)
  have sig' : bias / 4 * ((refDensity t n - refDensity t (-n)) / 2 -
      fluorScale * palette.mix control.2.2.1 (n 2 / belt)) ≺ d ^ k * fluorScale :=
    by aprice [sig, p]
  aprice [calErr n hn, calErr (-n) (hn.mono fun u => (rad_neg _).trans u), sig', bias_pos,
    show Ev (0 < d) from Ev.of_forall d_pos]

theorem probe (hc : Ev (control ∈ controlSet))
    (hi : Ev (∀ n : S2, Integrable (fun t => lerp t * rho t n.1) volume))
    (hf : target = flagship) (he : Ev (control.1 = 1)) (k : ℝ) :
    Ev (∀ n : S2, |(angle n.1 - angle (-n).1) / 2 -
      scaleReading * palette.mix control.2.2.1 (n.1 2 / belt)| ≤ d ^ k * |scaleReading|) := by
  filter_upwards [hi, read_point hc hf he k] with i hi hr n
  let v := scaleReading * palette.mix control.2.2.1 (n.1 2 / belt)
  let b := d ^ k * |scaleReading|
  have mul (z : ℝ) : ∫ t, lerp t * z = z := by rw [integral_mul_const, lerp_total, one_mul]
  change |(angle n.1 - angle (-n).1) / 2 - v| ≤ b
  rw [angle, angle, ← mul v, ← mul b, ← integral_sub (hi n) (hi (-n)), ← integral_div,
      ← integral_sub (((hi n).sub' (hi (-n))).div_const _) (lerp_int.mul_const _),
      ← Real.norm_eq_abs]
  apply norm_integral_le_of_norm_le (lerp_int.mul_const _)
  refine Eventually.of_forall fun t => ?_
  simp only [Real.norm_eq_abs, ← mul_sub, mul_div_assoc, abs_mul, abs_of_nonneg (lerp_nonneg t)]
  by_cases hl : lerp t = 0
  · simp [hl]
  exact mul_le_mul_of_nonneg_left (hr t (lerp_supp hl) _ (by rw [rad, n.2, Real.sqrt_one])) (lerp_nonneg t)

end

/-! ## The windows -/

open Wave.WStable Action.Strip

section
variable [Moment]

/-- Turning on the train in the overlap. -/
def enter (t : ℝ) := Real.smoothTransition ((t - time 1) / r2)

/-- Initial creation cutoff. -/
def opening (t : ℝ) := Real.smoothTransition ((t - time (-18)) / r2) - enter t

variable {t : ℝ}

theorem enter_zero (ht : t ≤ time 1) : enter t = 0 :=
  Real.smoothTransition.zero_of_nonpos
    (div_nonpos_of_nonpos_of_nonneg (sub_nonpos.mpr ht) r2_pos.le)

theorem enter_one (ht : time 2 ≤ t) : enter t = 1 := by
  refine Real.smoothTransition.one_of_one_le ((one_le_div r2_pos).mpr ?_)
  unfold time at *
  linarith only [ht]

theorem opening_eq (ht : time (-17) ≤ t) : opening t = 1 - enter t := by
  rw [opening, Real.smoothTransition.one_of_one_le ((one_le_div r2_pos).mpr _)]
  unfold time at *
  linarith only [ht]

theorem opening_supp (h : opening t ≠ 0) : t ∈ strip := by
  refine ⟨?_, ?_⟩
  · by_contra! ht
    have r := ht.le
    exact h (by rw [opening, enter_zero (r.trans (time_mono.monotone (by norm_num))),
      Real.smoothTransition.zero_of_nonpos (div_nonpos_of_nonpos_of_nonneg
        (sub_nonpos.mpr (r.trans (time_mono.monotone (by norm_num)))) r2_pos.le), sub_self])
  · by_contra! ht
    have g : time 2 ≤ t := le_trans (time_mono.monotone (by norm_num)) ht.le
    exact h (by rw [opening_eq (le_trans (time_mono.monotone (by norm_num)) g),
      enter_one g, sub_self])

theorem enter_smooth : ContDiff ℝ ∞ enter :=
  Real.smoothTransition.contDiff.comp ((contDiff_id.sub contDiff_const).div_const _)

theorem opening_smooth : ContDiff ℝ ∞ opening :=
  (Real.smoothTransition.contDiff.comp ((contDiff_id.sub contDiff_const).div_const _)).sub
    enter_smooth

end

section
omit [Request] [Design]

def veil (j : ℕ) (t : ℝ) := Real.smoothTransition (t - date j + π + 1 / 2)

theorem veil_gap (j : ℕ) (t : ℝ) : w (t - date j) = veil j t - veil (j+1) t := by
  unfold w veil date; push_cast
  ring_nf

theorem veil_smooth (j : ℕ) : ContDiff ℝ ∞ (veil j) :=
  Real.smoothTransition.contDiff.comp
    (((contDiff_id.sub contDiff_const).add contDiff_const).add contDiff_const)

theorem veil_zero {j : ℕ} {t : ℝ} (ht : t ≤ date j - 5) : veil j t = 0 :=
  Real.smoothTransition.zero_of_nonpos (by linarith only [ht, Real.pi_le_four])

theorem veil_one {j : ℕ} {t : ℝ} (ht : date j ≤ t) : veil j t = 1 :=
  Real.smoothTransition.one_of_one_le (by linarith only [ht, Real.two_le_pi])

end

section
variable [Moment]

theorem Short.early (h : Short) {j : ℕ} (hj : 10 ≤ j) {t : ℝ} (ht : t ≤ 0) :
    enter t - veil j t = 0 := by
  have r := h.pos (overlap_subset (left_mem_Icc.mpr (time_mono.monotone (by norm_num))))
  rw [enter_zero (ht.trans r.le), veil_zero, sub_self]
  have g := mul_le_mul Real.two_le_pi (Nat.cast_le.mpr hj) (Nat.cast_nonneg _) Real.pi_pos.le
  unfold date; push_cast at g; linarith only [ht, g]

theorem Short.late (h : Short) {j : ℕ} {t : ℝ} (hl : 1 ≤ t) (ht : date j ≤ t) :
    enter t - veil j t = 0 := by
  have r := h.lt (overlap_subset (right_mem_Icc.mpr (time_mono.monotone (by norm_num))))
  rw [enter_one ((r.le.trans (by norm_num)).trans hl), veil_one ht, sub_self]

end

section
variable [Scene] [Dial] [Fleet] [Strip.Seed] [Stage] [Voyage] [Shot]

def turn [UIdx] : Dens := fun n => angle n.1

/-- Cumulative density up through pulse `j-1`. -/
def layer [UIdx] (j : ℕ) (t : ℝ) : Dens := fun n =>
  opening t * rho t n.1 + (enter t - veil j t) * turn n

theorem layer_step [UIdx] (j : ℕ) (t : ℝ) (n : S2) :
    layer (j+1) t n = layer j t n + pulse j turn t n := by
  rw [layer, layer, pulse, veil_gap]; ring

theorem layer_supp [UIdx] (h : Short) {j : ℕ} (hj : 10 ≤ j) {T : ℝ}
    (hT : 1 ≤ T) (hd : date j ≤ T) {t : ℝ} (ht : t ∉ Icc 0 T) :
    layer j t = 0 := by
  have ho : opening t = 0 := by
    by_contra! g
    have w := opening_supp g
    exact ht ⟨(h.pos w).le, ((h.lt w).le.trans (by norm_num)).trans hT⟩
  have he : enter t - veil j t = 0 := by
    rw [mem_Icc, not_and_or, not_le, not_le] at ht
    exact ht.elim (fun g => h.early hj g.le) (fun g => h.late (hT.trans g.le) (hd.trans g.le))
  funext n; rw [layer, ho, he, zero_mul, zero_mul, add_zero]; rfl

end

/-! ## Window jets -/

section
omit [Request] [Design]

variable {B : Budget} {X Y E : Type*}
  [NormedAddCommGroup X] [NormedSpace ℝ X]
  [NormedAddCommGroup Y] [NormedSpace ℝ Y]
  [NormedAddCommGroup E] [NormedSpace ℝ E]

theorem center (x : Hy X) : AllJetAt B 1 (fun y => y - x) x := by
  simp only [sub_eq_neg_add]
  apply AllJetAt.comp_add_left (-x) (f := fun y => y) (AllJetAt.id _)
  simp only [neg_add_cancel, norm_zero]; aprice []

theorem pull (L : X →L[ℝ] Y) {x : Hy X} {f : Hy (Y → E)} {a : Hy ℝ}
    (hf : AllJetAt B a f (L x)) :
    AllJetAt B a (fun y => f (L y)) x := by
  apply AllJetAt.comp_centered hf
  simp only [← map_sub]
  exact (center _).map _

theorem times {f g : Hy (X → ℝ)} {x : Hy X} {a : Hy ℝ}
    (hf : AllJetAt B 1 f x) (hg : AllJetAt B a g x) :
    AllJetAt B a (fun y => f y * g y) x := by
  simpa only [one_mul] using hf.mul hg

theorem step_jet (B : Budget) (t : Hy ℝ) : AllJetAt B 1 Real.smoothTransition t := by
  by_cases h : Ev (t < 0)
  · exact AllJetAt.zero.congr (h.mono fun u =>
      (gt_mem_nhds u).mono fun _ w => Real.smoothTransition.zero_of_nonpos w.le)
  by_cases g : Ev (1 < t)
  · refine (AllJetAt.const (c := 1) (by aprice [])).congr ?_
    exact g.mono fun u => (lt_mem_nhds u).mono fun _ w => Real.smoothTransition.one_of_one_le w.le
  exact AllJetAt.of_compact isCompact_Icc (fun _ _ => Real.smoothTransition.contDiff.contDiffAt)
    (((ev_not.mpr h).and (ev_not.mpr g)).mono fun u => ⟨not_lt.mp u.1, not_lt.mp u.2⟩)

theorem root_jet (B : Budget) (t : Hy ℝ) :
    AllJetAt B 1 (fun s => Ramp.root s ^ 2) t := by
  by_cases h : Ev (t ∈ Icc 0 1)
  · exact AllJetAt.of_compact isCompact_Icc (fun _ _ => (Ramp.root_smooth.pow _).contDiffAt) h
  refine AllJetAt.zero.congr ((ev_not.mpr h).mono fun u => ?_)
  filter_upwards [isClosed_Icc.isOpen_compl.mem_nhds u] with s hs
  rw [mem_compl_iff, mem_Icc, not_and_or, not_le, not_le] at hs
  simp [Ramp.root_zero (hs.imp le_of_lt le_of_lt)]

theorem veil_jet (B : Budget) (t : Hy ℝ) (j : Hy ℕ) : AllJetAt B 1 (veil j) t := by
  apply AllJetAt.comp_centered (f := fun s => s - date j + π + 1/2) (step_jet _ _)
  simpa only [add_sub_add_right_eq_sub, sub_sub_sub_cancel_right] using center t (B := B)

end

section
variable [Scene] [sp : Sparse]
include sp

theorem stretch (a t : Hy ℝ) :
    AllJetAt puff 1 (fun s => (s - a) / r2 - (t - a) / r2) t := by
  simp only [← sub_mul, sub_sub_sub_cancel_right, div_eq_mul_inv]
  exact times (center _) (.const (by aprice [air]))

theorem enter_jet (t : Hy ℝ) : AllJetAt puff 1 enter t :=
  (step_jet _ _).comp_centered (f := fun s => (s - time 1) / r2) (stretch _ _)

theorem opening_jet (t : Hy ℝ) : AllJetAt puff 1 opening t :=
  ((step_jet _ _).comp_centered (f := fun s => (s - time (-18)) / r2)
    (stretch _ _)).sub (enter_jet t)

theorem lerp_jet (t : Hy ℝ) : AllJetAt puff 1 lerp t :=
  times (.const (by aprice [air])) <|
    (root_jet _ _).comp_centered (f := fun s => (s - time 1) / r2) (stretch _ _)

end

/-! ## Smoothness at the angular level -/

section

variable [Scene] [Dial] [Fleet] [Strip.Seed] [Stage] [Voyage] [Shot]

/-- Cost of angular energy. -/
def Gloss : Prop := ∀ (t : Hy ℝ) (n : Hy S2), Ev (t ∈ strip) →
  AllJetAt puff 1 (fun x => rho x.1 (sph.toSph x.2).1) (t, n.1)

variable [sp : Sparse]
include sp

omit sp in
theorem Gloss.clip (gl : Gloss) (u : Hy (ℝ → ℝ)) (t : Hy ℝ) (n : Hy S2)
    (hu : AllJetAt puff 1 u t) (us : Ev (Function.support u ⊆ strip)) :
    AllJetAt puff 1 (fun x => u x.1 * rho x.1 (sph.toSph x.2).1) (t, n.1) := by
  by_cases ht : Ev (t ∈ strip)
  · exact times (pull (ContinuousLinearMap.fst ℝ ℝ (V 3)) (x := (t, n.1)) hu) (gl t n ht)
  refine AllJetAt.zero.congr ?_
  filter_upwards [ev_not.mpr ht, us] with i hi hs
  filter_upwards [continuousAt_fst.eventually (isClosed_Icc.isOpen_compl.mem_nhds hi)] with y hy
  exact (mul_eq_zero_of_left (not_ne_iff.mp (mt (@hs _) hy)) _)

theorem Gloss.init (gl : Gloss) (t : Hy ℝ) (n : Hy S2) :
    AllJetAt puff 1 (fun x => opening x.1 * rho x.1 (sph.toSph x.2).1) (t, n.1) :=
  gl.clip opening t n (opening_jet t) (.of_forall fun h => opening_supp h)

theorem Gloss.read (gl : Gloss) (t : Hy ℝ) (n : Hy S2) :
    AllJetAt puff 1 (fun x => lerp x.1 * rho x.1 (sph.toSph x.2).1) (t, n.1) :=
  gl.clip lerp t n (lerp_jet t) (.of_forall fun h => overlap_subset (lerp_supp h))

theorem Gloss.lerp_int (gl : Gloss) :
    Ev (∀ n : S2, Integrable (fun t => lerp t * rho t n.1) volume) := by
  refine ev_forall.mpr fun n => ?_
  have c : Ev (Continuous (fun t => lerp t * rho t n.1)) := by
    simp only [continuous_iff_continuousAt]
    refine ev_forall.mpr fun t => ?_
    filter_upwards [(gl.read t n 0).cd] with i hi
    have h := hi.continuousAt.comp (f := fun s => (s, n.1))
      (continuousAt_id.prodMk continuousAt_const)
    simpa only [Function.comp_def, show sph.toSph n.1 = n from sph.toSph_incl n] using h
  filter_upwards [c] with i hi
  exact hi.integrable_of_hasCompactSupport
    (HasCompactSupport.of_support_subset_isCompact isCompact_Icc
      (fun _ h => lerp_supp (left_ne_zero_of_mul h)))

theorem Gloss.spray (gl : Gloss) : Spray turn := by
  constructor
  intro n
  have h : AllJetAt puff (1 * volume.real overlap)
      (fun y => ∫ t in overlap, lerp t * rho t (sph.toSph y).1) n.1 :=
    AllJetAt.setIntegral_compact (.of_forall fun [_] => isCompact_Icc)
      (fun t _ => pull ((ContinuousLinearEquiv.prodComm ℝ (V 3) ℝ).toContinuousLinearMap)
        (x := (n.1, t)) (gl.read t n))
  refine (h.mono ?_).congr (.of_forall (.of_forall (fun y =>
    (setIntegral_eq_integral_of_forall_compl_eq_zero
      (fun t ht => mul_eq_zero_of_left (not_ne_iff.mp (mt lerp_supp ht)) _)).symm)))
  simp only [overlap, Real.volume_real_Icc, time]
  price []

theorem Gloss.layer_jet (gl : Gloss) (j : Hy ℕ) (t : Hy ℝ) (n : Hy S2) :
    AllJetAt puff 1 (fun x => layer j x.1 (sph.toSph x.2)) (t, n.1) :=
  (gl.init t n).add (times
    (pull (ContinuousLinearMap.fst ℝ ℝ (V 3)) (x := (t, n.1))
      ((enter_jet t).sub (veil_jet _ t j)))
    (pull (ContinuousLinearMap.snd ℝ ℝ (V 3)) (x := (t, n.1)) (gl.spray.jets n)))

theorem Gloss.drip (gl : Gloss) : Drip (layer 10) where
  jets := gl.layer_jet 10
  supp := by
    have h : date 10 ≤ 100 := by unfold date; push_cast; linarith only [Real.pi_le_four]
    exact short.mono fun hs _ ht => layer_supp hs le_rfl (by norm_num) h ht

end

/-! ## Solder in local coordinates -/

open scoped Matrix.Norms.Elementwise FastInstances.Elementwise
sb_fix_matrix

local notation "lim" => Ultra.Near

section

omit [Request] [Design] in
theorem jet_surface [LocalGeoAPI] [HPeriod]
    {E : Type} [NormedAddCommGroup E] [NormedSpace ℝ E]
    {d : ℕ} {f : V d → ESU} {g : Hy (ESU → E)} {B : Budget} {a : Hy ℝ}
    {x : Hy (V d)} {z : V d}
    (hg : Coeff B a g) (hf : CdAt (flat d) ESU ∞ f z) (hx : lim (𝓝 z) x) :
    AllJetAt B a (fun y => g (f y)) x := by
  obtain ⟨s, r, hr, e⟩ := GeoPatch.cover (f z)
  have v : s.valid (f z) := e ▸ s.valid_pt r
  have c := cdAt_flat_iff.mp ((s.cdAt_loc v).comp z hf)
  have h : Ev (‖s.loc (f x)‖ ≤ 25/64) := by
    have l : ‖(s.loc ∘ f) z‖ < 25/64 := by
      rw [Function.comp_apply, ← e, s.loc_pt]
      exact hr.trans_lt (by norm_num)
    exact ((hx.map c.continuousAt).norm.ev_lt (Ultra.Near.const _) l).mono fun p => p.le
  refine ((AllJetAt.of_near c hx).comp_left (Patch.jet_of_coeff s hg h)).congr ?_
  have hs : ∀ᶠ y in 𝓝 z, s.valid (f y) :=
    hf.continuousAt.eventually (s.isOpen_valid.mem_nhds v)
  refine (hx.tendsto.eventually hs.eventually_nhds).mono fun i u => u.mono fun t ht => ?_
  exact congrArg g (s.pt_loc ht).symm

variable [Scene] [sp : Sparse] [Stage] [stage : StageCost]
include sp stage

theorem solder_lim (b : Bool) (p : Hy ESU) : lim (𝓝 1) (splitSolder b p) := by
  have h : ‖splitSolder b p - 1‖ ≲[.base] kitSize := (StageCost.solder b).bound [] p
  apply near_nhds_iff.mpr
  simp only [dist_eq_norm]
  unfold kitSize at h
  price [h]

theorem solder_jet [LocalGeoAPI] (B : Budget) (b : Bool)
    {d : ℕ} {f : V d → ESU} {x : Hy (V d)} {z : V d}
    (hf : CdAt (flat d) ESU ∞ f z) (hx : lim (𝓝 z) x) :
    AllJetAt B 1 (fun y => splitSolder b (f y)) x := by
  have h := jet_surface (StageCost.solder b) hf hx
  have h₁ : kitSize ≲[.base] 1 := by unfold kitSize; price []
  simpa only [sub_add_cancel] using
    (((h.mono h₁).mono_budget (Budget.base_le B)).add
      (AllJetAt.const (c := 1) (by aprice [])))

end

section
omit [Request] [Design]

variable {B : Budget} {a : Hy ℝ}
  {X E F G : Type} [NormedAddCommGroup X] [NormedSpace ℝ X]
    [NormedAddCommGroup E] [NormedSpace ℝ E]
    [NormedAddCommGroup F] [NormedSpace ℝ F]
    [NormedAddCommGroup G] [NormedSpace ℝ G]

theorem jet_linear [FiniteDimensional ℝ F]
    (R : E → F → G) {z : E}
    (hR : ∀ y, ContDiffAt ℝ ∞ (Function.uncurry R) (z, y))
    (hL : ∀ p, IsLinearMap ℝ (R p))
    {e : Hy (X → E)} {v : Hy (X → F)} {x : Hy X}
    (he : AllJetAt B 1 e x) (hz : lim (𝓝 z) (e x))
    (ha : Ev (0 < a)) (hv : AllJetAt B a v x) :
    AllJetAt B a (fun y => R (e y) (v y)) x := by
  let d : Hy ℝ := a + ‖v x‖
  have dp : Ev (0 < d) := ha.mono fun h => add_pos_of_pos_of_nonneg h (norm_nonneg _)
  have hda : d ≐[B] a := by unfold d; aprice [ha, hv.val]
  have hd : Ev (‖d⁻¹ • v x‖ ≤ 1) := by
    simp only [norm_smul]
    unfold d; aprice [ha]
  obtain ⟨y, hy⟩ := exists_near_of_norm_le hd
  have hy' : AllJetAt B 1 (fun p => d⁻¹ • v p) x :=
    (hv.const_smul (Budget.Bound.refl d⁻¹)).mono (by aprice [dp, hda])
  have h : AllJetAt B 1 (fun p => R (e p) (d⁻¹ • v p)) x :=
    (he.prodMk hy').comp_left (AllJetAt.of_near (hR y) (hz.prodMk hy))
  refine ((h.const_smul hda.1).mono (by aprice [])).congr ?_
  exact dp.mono fun g => .of_forall fun p => by
    beta_reduce
    rw [← (hL _).map_smul, smul_inv_smul₀ g.ne']

theorem sq_jet {v : Hy (X → Mat 3 3)} {x : Hy X} (hv : AllJetAt B a v x) :
    AllJetAt B (a*a) (fun p => scrSq (v p)) x := by
  simp only [scrSq, sq]
  exact AllJetAt.sum fun i _ => AllJetAt.sum fun j _ =>
    let q := hv.map (Matrix.entryLinearMap _ _ i j).toContinuousLinearMap
    q.mul q

theorem read_jet [Screen.API]
    {e : Hy (X → Mat 4 4)} {n : Hy (X → V 3)} {v : Hy (X → State)} {x : Hy X} {n₀ : V 3}
    (he : AllJetAt B 1 e x) (he' : lim (𝓝 1) (e x))
    (hn : AllJetAt B 1 n x) (hn' : lim (𝓝 n₀) (n x))
    (ha : Ev (0 < a)) (hv : AllJetAt B a v x) :
    AllJetAt B a (fun y => Screen.read (e y) (n y) (v y)) x :=
  jet_linear (G := Mat 3 3) (E := Mat 4 4 × V 3) (F := State)
    (x := x) (z := (1, n₀)) (e := fun y => (e y, n y)) (v := v)
    (fun p => Screen.read p.1 p.2)
    (fun y => (Screen.API.read_smooth (Screen.API.regular_one _) y).comp
      (f := fun p : (Mat 4 4 × V 3) × State => (p.1.1, p.1.2, p.2)) ((1, n₀), y)
      (contDiffAt_fst.fst.prodMk
        (contDiffAt_fst.snd.prodMk contDiffAt_snd)))
    (fun _ => Screen.API.read_lin ..) (he.prodMk hn) (he'.prodMk hn') ha hv

theorem inverse_smooth [Screen.API] (n₀ : V 3) :
    ContDiffAt ℝ ∞
      (fun y : ℝ × Mat 4 4 × V 3 => (Screen.weightAt y.1 y.2.1 y.2.2)⁻¹)
      (1, 1, n₀) := by
  have hr := Screen.API.regular_one n₀
  have wp := Screen.API.weight_pos (by rw [S3.z_one]; exact one_ne_zero) hr
  rw [Screen.weight, S3.z_one] at wp
  exact (Screen.API.weightAt_smooth hr 1).inv wp.ne'

end

/-! ## Conormal estimate

We slide the radial integral along with the pulse, using the same
coordinates as in the strip cost credit. At fixed offset the sharp
cost then applies to *all* tangential derivatives.
-/

section
variable [Moment]

def band := Icc (0.7*r0) (1.3*r0)

theorem iris_supp {r : ℝ} (hr : iris r ≠ 0) : r ∈ band := by
  constructor
  · by_contra! h
    have := (div_lt_iff₀ r0_pos).mpr h
    exact hr (by rw [iris, Real.smoothTransition.zero_of_nonpos (by linarith only [this]), zero_mul])
  · by_contra! h
    have := (lt_div_iff₀ r0_pos).mpr h
    exact hr (mul_eq_zero_of_right _ (Real.smoothTransition.zero_of_nonpos
      (by linarith only [this])))

theorem iris_one {r : ℝ} (h : |r-r0| < r0/10) : iris r = 1 := by
  obtain ⟨hl, hu⟩ := abs_lt.mp h
  have a : 0.9 ≤ r / r0 := (le_div_iff₀ r0_pos).mpr (by linarith only [hl])
  have b : r / r0 ≤ 1.1 := (div_le_iff₀ r0_pos).mpr (by linarith only [hu])
  unfold iris
  rw [Real.smoothTransition.one_of_one_le (by linarith only [a]),
      Real.smoothTransition.one_of_one_le (by linarith only [b]), one_mul]

theorem band_pos {r : ℝ} (hr : r ∈ band) : 0 < r :=
  lt_of_lt_of_le (mul_pos (by norm_num) r0_pos) hr.1

theorem Short.band_small (h : Short) {r : ℝ} (hr : r ∈ band) : r < π / 2 :=
  hr.2.trans_lt (by linarith only [h.small, Real.two_le_pi])

end

section
variable [Scene] [sp : Sparse]
include sp

theorem band_lim {r : Hy ℝ} (hr : Ev (r ∈ band)) : lim (𝓝 0) r := by
  simp only [band, mem_Icc] at hr
  apply near_zero_iff.mpr
  price [hr]

theorem strip_lim {t : Hy ℝ} (ht : Ev (t ∈ strip)) : lim (𝓝 0) t := by
  simp only [strip, time, mem_Icc] at ht
  apply near_zero_iff.mpr
  price [ht]

theorem iris_jet (r : Hy ℝ) : AllJetAt puff 1 iris r := by
  have h : AllJetAt puff 1 (fun s => 20 * ((s-r) * r0⁻¹)) r :=
    times (.const (by aprice [])) (times (center _) (.const (by price [air])))
  refine times (AllJetAt.comp_centered (f := fun s => 20 * (s / r0) - 17)
    (step_jet _ _) ?_) (AllJetAt.comp_centered (f := fun s => 23 - 20 * (s / r0))
    (step_jet _ _) ?_)
  · simpa only [sub_mul, mul_sub, div_eq_mul_inv, sub_sub_sub_cancel_right] using h
  · simpa only [sub_mul, mul_sub, div_eq_mul_inv, sub_sub_sub_cancel_left, neg_sub] using h.neg

theorem strap_puff : strap ≤ puff :=
  have hh : Huge 0 r2⁻¹ := huge_d.mono (by price [])
  (hh.poly_le_iff (Budget.subpow_powers ..)).mpr (by aprice [air])

/-- At size `m` we can absorb even the smooth-region loss. -/
theorem plush {X F : Type*} [NormedAddCommGroup X] [NormedSpace ℝ X]
    [NormedAddCommGroup F] [NormedSpace ℝ F]
    {f : Hy (X → F)} {x : Hy X} (h : AllJetAt rope m f x) :
    AllJetAt puff (Real.sqrt m) f x := by
  intro k
  refine ⟨(h k).cd, ?_⟩
  price [(h k).bound, mist_faint, swallowed]

end

namespace Slice

abbrev Base := ℝ × V 3
abbrev Bundle := Base × ℝ

/-- Angular argument. -/
def dir (z : Base) : V 3 := (sph.toSph z.2).1

omit [Request] [Design] in
theorem rad_dir (z : Base) : rad (dir z) = 1 :=
  rad_eq_one.mpr (sph.toSph z.2).2

omit [Request] [Design] in
theorem dir_unit {z : Base} (hz : rad z.2 = 1) : dir z = z.2 :=
  congrArg sph.incl (sph.toSph_incl ⟨z.2, rad_eq_one.mp hz⟩)

section
variable [Moment]

def bulk (u : ℝ) := m + |u|

theorem bulk_pos (u : ℝ) : 0 < bulk u :=
  add_pos_of_pos_of_nonneg m_pos (abs_nonneg _)

def cost (u : ℝ) := Real.sqrt m + m / bulk u

theorem cost_pos (u : ℝ) : 0 < cost u :=
  add_pos (Real.sqrt_pos_of_pos m_pos) (div_pos m_pos (bulk_pos _))

def fee (u : ℝ) := 1 + m / bulk u ^ 2

theorem fee_pos (u : ℝ) : 0 < fee u :=
  add_pos zero_lt_one (div_pos m_pos (pow_pos (bulk_pos _) _))

/-- coordinates based at offset u. -/
def roll (u : ℝ) (p : Bundle) : Bundle := (p.1, u + bulk u * p.2)

theorem roll_zero (u : ℝ) (z : Base) : roll u (z, 0) = (z, u) := by simp [roll]

end

variable [Scene] [Dial] [Fleet] [Strip.Seed] [Stage] [Voyage] [Shot]

section
variable [UIdx]

def crest (z : Base) := rim (slide control) z.1 (dir z)

def radius (p : Bundle) := crest p.1 - p.2

def coord (p : Bundle) : V 4 := tx p.1.1 (radius p • dir p.1)

def site (p : Bundle) : ESU := ESU.exp (coord p)

def body (p : Bundle) : Action.State := paper (seed control) (site p)

/-- The physical radius integrand, in the offset variable. -/
def charge (p : Bundle) : ℝ :=
  let n := dir p.1
  let r := radius p
  let e := (pump (site p)).solder
  (2*m)⁻¹ * ((Real.sin r ^ 2 * iris r ^ 2 / Screen.weightAt (Real.cos r) e n) *
    scrSq (Screen.read e n (body p)))

theorem charge_band {p : Bundle} (hp : charge p ≠ 0) : radius p ∈ band := by
  apply iris_supp
  intro h; exact hp (by simp [charge, h])

omit [Stage] in
theorem space_coord (p : Bundle) : space (coord p) = radius p • dir p.1 :=
  funext fun i => tx_succ p.1.1 (radius p • dir p.1) i

omit [Stage] in
theorem site_eq (p : Bundle) : site p = polar p.1.1 (dir p.1) (radius p) := by
  rw [site, ESU.exp, polar, space_coord, coord, tx_zero]

theorem from_charge (z : Base) : rho z.1 (dir z) = ∫ u, charge (z, u) := by
  rw [← integral_sub_left_eq_self (fun u => charge (z, u)) volume (crest z)]
  simp only [rho, Screen.weight, S3.z_exp, rad_smul, rad_dir, mul_one, Real.cos_abs,
    charge, integral_const_mul, body, site_eq, radius, polar, sub_sub_cancel]

omit [Stage] in
theorem on_chart (u : ℝ) (z : Base) (hz : rad z.2 = 1) :
    (site ∘ roll u) =ᶠ[𝓝 (z, 0)] fun p =>
      chart (slide control) z.1 z.2 (radius (z, u)) (p.1.1-z.1, p.1.2-z.2, p.2) := by
  have hn : z.2 ≠ 0 := fun h => by simp [h] at hz
  filter_upwards [(continuousAt_fst.snd.eventually_ne hn)] with p hp
  simp only [Function.comp_apply, site_eq, radius, crest, chart, width, dir_unit hz,
    roll, bulk, add_sub_cancel, sub_sub_cancel]
  have d : dir p.1 = (rad p.1.2)⁻¹ • p.1.2 := sph.incl_toSph hp
  rw [d]

end

/-- The strip splits into a calmer portion and a pulse; also before
creation it's blank. -/
structure Source : Prop where
  split : Ev (∀ p, paper (seed control) p =
    graph (calm control - pump) p + graph (seed control - calm control) p)
  blank : Ev (∀ p : ESU, p.1 < time (-10) → 0 < ESU.z p → paper (seed control) p = 0)
  folds : Folds control

/-- Fixed place to estimate, and its limiting direction. -/
structure Spot (z : Hy Base) (n : V 3) : Prop extends Source where
  unit : Ev (rad z.2 = 1)
  timing : Ev (z.1 ∈ strip)
  angle : lim (𝓝 n) z.2

namespace Spot

variable {z : Hy Base} {n : V 3} (s : Spot z n)
include s

theorem nd : n ≠ 0 := by
  have e := (s.angle.map_nhds (continuous_rad.continuousAt)).eq_of_const s.unit
  intro h; rw [h, rad_zero] at e; exact zero_ne_one e

theorem dir_lim : lim (𝓝 n) (dir z) :=
  s.angle.congr (s.unit.mono fun h => (dir_unit h).symm)

variable [sp : Sparse]
include sp

theorem time_lim : lim (𝓝 0) z.1 := strip_lim s.timing

theorem base_lim : lim (𝓝 (0, n)) z := s.time_lim.prodMk s.angle

theorem base_jet : AllJetAt puff 1 (fun y => y) z :=
  AllJetAt.of_near contDiffAt_id s.base_lim

theorem dir_jet : AllJetAt puff 1 dir z := by
  refine AllJetAt.of_near ?_ s.base_lim
  exact ((contDiffAt_dir s.nd).comp ((0, n):Base) contDiffAt_snd).congr_of_eventuallyEq
    ((continuousAt_snd.eventually_ne s.nd).mono fun _ => sph.incl_toSph)

theorem slip_jet :
    AllJetAt puff (Real.sqrt m) (fun y => slide control y.1 (dir y)) z :=
  (s.base_jet.fst.prodMk s.dir_jet).comp_left (plush (s.folds.slip _ _))

theorem crest_jet : AllJetAt puff 1 crest z :=
  (s.base_jet.fst.sub (.const (by unfold edgeTime; price []))).sub
    (s.slip_jet.mono (by price []))

theorem crest_lim : lim (𝓝 0) (crest z) := by
  apply near_zero_iff.mpr
  unfold crest rim edgeTime
  price [s.slip_jet.val, near_zero_iff.mp s.time_lim, swallowed, puff_faint]

theorem ctr_jet : AllJetAt puff 1 (fun p : Bundle => p) (z, 0) :=
  AllJetAt.of_near contDiffAt_id (s.base_lim.prodMk (.const _))

variable {u : Hy ℝ}

theorem radius_cts (u : Hy ℝ) :
    Ev (ContinuousAt (fun p => radius (roll u p)) (z, 0)) := by
  filter_upwards [(s.crest_jet 0).cd] with i hi
  exact (hi.continuousAt.comp_of_eq continuousAt_fst rfl).sub
    (continuousAt_const.add (continuousAt_const.mul continuousAt_snd))

variable (hb : Ev (radius (z, u) ∈ band))
include hb

theorem u_lim : lim (𝓝 0) u := by
  simpa only [radius, sub_sub_cancel, sub_zero] using s.crest_lim.sub (band_lim hb)

theorem radius_jet : AllJetAt puff 1 (fun p => radius (roll u p)) (z, 0) := by
  have hu := near_zero_iff.mp (s.u_lim hb)
  refine (s.ctr_jet.fst.comp_left s.crest_jet).sub
    ((AllJetAt.const ?_).add (times (AllJetAt.const ?_) s.ctr_jet.snd))
  · aprice [hu]
  · unfold bulk; price [hu]

theorem coord_lim : lim (𝓝 0) (coord (z, u)) := by
  simpa only [zero_smul, Prod.mk_zero_zero, map_zero] using!
    (s.time_lim.prodMk ((band_lim hb).smul s.dir_lim)).map_nhds
      (txCLE 3).continuous.continuousAt

theorem coord_jet : AllJetAt puff 1 (fun p => coord (roll u p)) (z, 0) := by
  have d := s.ctr_jet.fst.comp_left s.dir_jet
  have j := (s.radius_jet hb).smul d
  simp only [one_mul] at j
  exact (s.ctr_jet.fst.fst.prodMk j).map (txCLE 3).toContinuousLinearMap

theorem e_jet [StageCost] [LocalGeoAPI] :
    AllJetAt puff 1 (fun p => (pump (site (roll u p))).solder) (z, 0) := by
  exact (s.coord_jet hb).comp_left (solder_jet puff true (ESU.cd_exp _)
    ((s.coord_lim hb).congr (.of_forall (by intro; rw [roll_zero]))))

theorem early_body (ht : Ev (z.1 < time (-10))) :
    Ev ((fun p => body (roll u p)) =ᶠ[𝓝 (z, 0)] 0) := by
  filter_upwards [ht, s.radius_cts u, s.blank, hb, short] with i hi c bl b h
  have g : radius (roll u (z, 0)) ∈ Ioo 0 (π/2) :=
    by rw [roll_zero]; exact ⟨band_pos b, h.band_small b⟩
  filter_upwards [c.eventually (isOpen_Ioo.mem_nhds g), continuousAt_fst.fst.eventually
    (gt_mem_nhds hi)] with p hp ht
  rw [body, site_eq]
  refine bl _ ht ?_
  simp only [ESU.z, polar, S3.z_exp, rad_smul, rad_dir, mul_one, Real.cos_abs]
  exact Real.cos_pos_of_mem_Ioo ⟨by linarith only [hp.1, Real.pi_pos], hp.2⟩

theorem calm_body (ht : Ev (z.1 ∈ Strip.span)) :
    AllJetAt puff (Real.sqrt m)
      (fun p => graph (calm control - pump) (site (roll u p))) (z, 0) := by
  refine (s.coord_jet hb).comp_left (plush (s.folds.smooth _ ?_))
  filter_upwards [ht, hb, short] with i hi b h
  rw [roll_zero, space_coord, rad_smul, rad_dir, mul_one, abs_of_pos (band_pos b),
    coord, tx_zero]
  exact ⟨hi, (h.band_small b).le⟩

theorem pulse_body (ht : Ev (z.1 ∈ Strip.span)) :
    AllJetAt puff (m/bulk u)
      (fun p => graph (seed control - calm control) (site (roll u p))) (z, 0) := by
  have j := (s.folds.pulse.sharp z.1 z.2 (radius (z, u)) (ht.and (s.unit.and hb))).mono_budget
    strap_puff
  have off : AllJetAt puff 1
      (fun p : Bundle => (p.1.1-z.1, p.1.2-z.2, p.2)) (z, 0) := by
    have r := (center (B := puff) (X := Bundle) (z, 0)).fst
    exact r.fst.prodMk (r.snd.prodMk s.ctr_jet.snd)
  refine ((off.comp_left (j.congr_point (.of_forall (by simp [Prod.mk_zero_zero])))).congr ?_).mono ?_
  · exact s.unit.mono fun h => (on_chart u z h).mono fun _ hp => congrArg _ hp
  · refine Budget.Bound.of_abs_le ?_
    filter_upwards [s.unit] with i hi
    simp only [width, radius, crest, dir_unit hi, sub_sub_cancel, bulk, pow_one, le_refl]

theorem body_jet :
    AllJetAt puff (cost u) (fun p => body (roll u p)) (z, 0) := by
  by_cases h : Ev (z.1 < time (-10))
  · exact AllJetAt.zero.congr (s.early_body hb h)
  have ht := ((ev_not.mpr h).and s.timing).mono fun g =>
    show z.1 ∈ Strip.span from ⟨not_lt.mp g.1, g.2.2.trans (time_mono.monotone (by norm_num))⟩
  refine (((s.calm_body hb ht).mono ?_).add ((s.pulse_body hb ht).mono ?_)).congr
    (s.split.mono fun g => .of_forall fun _ => g _)
  all_goals unfold cost bulk; price []

variable [st : StageCost] [geo : LocalGeoAPI] [sc : Screen.API]
include st geo sc

omit hb in
theorem charge_jet :
    AllJetAt puff (fee u) (fun p => charge (roll u p)) (z, 0) := by
  by_cases hb : Ev (radius (z, u) ∈ band)
  swap
  · refine AllJetAt.zero.congr ?_
    filter_upwards [ev_not.mpr hb, s.radius_cts u] with i bi ci
    rw [← roll_zero] at bi
    filter_upwards [ci.eventually (isClosed_Icc.isOpen_compl.mem_nhds bi)] with y hy
    exact not_ne_iff.mp (mt charge_band hy)
  have r := s.radius_jet hb
  have near := (band_lim hb).congr (y := radius (roll u (z, 0))) (.of_forall (by simp [roll_zero]))
  have si := r.comp_left (.of_near Real.contDiff_sin.contDiffAt near)
  have co := r.comp_left (.of_near Real.contDiff_cos.contDiffAt near)
  have co' := near.map Real.continuous_cos.continuousAt
  rw [Real.cos_zero] at co'
  have cut := r.comp_left (iris_jet _)
  have e := s.e_jet hb
  have d := s.ctr_jet.fst.comp_left s.dir_jet
  have e' : lim (𝓝 1) (pump (site (roll u (z, 0)))).solder := solder_lim true _
  have w := (co.prodMk (e.prodMk d)).comp_left
    (.of_near (inverse_smooth n) (co'.prodMk (e'.prodMk s.dir_lim)))
  have rd := read_jet e e' d s.dir_lim (.of_forall (cost_pos u)) (s.body_jet hb)
  unfold charge
  simp only [sq, div_eq_mul_inv]
  refine ((AllJetAt.const (.refl _)).mul (times
    (times (times (times si si) (times cut cut)) w)
    (sq_jet rd))).mono ?_
  unfold fee cost bulk; price []

omit hb in
theorem charge_cd (k : ℕ) :
    Ev (ContDiffAt ℝ k charge (z, u)) := by
  filter_upwards [(s.charge_jet (u := u) k).cd] with i hi
  let un (p : Bundle) := (p.1, (p.2-u)/bulk u)
  have g : ContDiff ℝ k un :=
    contDiff_fst.prodMk ((contDiff_snd.sub contDiff_const).div_const _)
  rw [← show un (z, u) = (z, 0) by simp [un]] at hi
  refine (hi.comp _ g.contDiffAt).congr_of_eventuallyEq (.of_forall fun p => ?_)
  suffices p = roll u (un p) from congrArg charge this
  simp only [roll, un, mul_div_cancel₀ _ (bulk_pos _).ne', add_sub_cancel, Prod.mk.eta]

omit hb in
theorem charge_flat :
    AllJetAt puff (fee u) (fun y => charge (y, u)) z := by
  intro k
  simpa only [roll_zero] using (s.charge_jet (u := u) k).partial_left

end Spot
end Slice

/-! ## Integrating in the radius -/

namespace Slice

section
variable [Moment]

theorem fee_continuous : Continuous fee :=
  continuous_const.add <| continuous_const.div ((continuous_const.add continuous_id.abs).pow _)
    fun x => pow_ne_zero _ (bulk_pos x).ne'

theorem fee_total : ∫ u in Icc (-1 : ℝ) 1, fee u ≤ 4 := by
  have low : ∫ u in (-1 : ℝ)..0, fee u = ∫ u in (0 : ℝ)..1, fee u := by
    simpa only [fee, bulk, abs_neg, neg_zero] using
      (intervalIntegral.integral_comp_neg (a:=0) (b:=1) fee).symm
  have hd (x : ℝ) (hx : x ∈ uIcc (0 : ℝ) 1) :
      HasDerivAt (fun u => u + u / (m+u)) (fee x) x := by
    rw [uIcc_of_le zero_le_one] at hx
    have p := add_pos_of_pos_of_nonneg m_pos hx.1
    simpa only [fee, bulk, abs_of_nonneg hx.1, one_mul, mul_one, add_sub_cancel_right] using!
      (hasDerivAt_id' x).add ((hasDerivAt_id' x).div ((hasDerivAt_id' x).const_add m) p.ne')
  have hi := fee_continuous.intervalIntegrable 0 1 (μ := volume)
  rw [integral_Icc_eq_integral_Ioc, ← intervalIntegral.integral_of_le (by norm_num),
      ← intervalIntegral.integral_add_adjacent_intervals
        (fee_continuous.intervalIntegrable (-1) _) hi, low,
      intervalIntegral.integral_eq_sub_of_hasDerivAt hd hi, zero_div, add_zero, sub_zero]
  aprice [m_pos]

end

variable [Scene] [sp : Sparse] [Dial] [Fleet] [Strip.Seed] [Stage] [Voyage] [Shot]
include sp

theorem Spot.crop {z : Hy Base} {n : V 3} (s : Spot z n) :
    Ev ((fun y => rho y.1 (dir y)) =ᶠ[𝓝 z] fun y =>
      ∫ u in Icc (-1 : ℝ) 1, charge (y, u)) := by
  have h : Ev (crest z ∈ Ioo (-0.1 : ℝ) 0.1) :=
    s.crest_lim.mem (Ioo_mem_nhds (by norm_num) (by norm_num))
  filter_upwards [(s.crest_jet 0).cd, h, short] with i hi ci hs
  filter_upwards [hi.continuousAt.eventually (isOpen_Ioo.mem_nhds ci)] with y hy
  rw [from_charge]
  refine (setIntegral_eq_integral_of_forall_compl_eq_zero (fun u hu => ?_)).symm
  by_contra! hn
  have hb : crest y - u ∈ band := charge_band hn
  exact hu ⟨by linarith only [hy.1, hb.2, hs.small], by linarith only [hy.2, band_pos hb]⟩

variable [st : StageCost] [geo : LocalGeoAPI] [sc : Screen.API]
include st geo sc

theorem Spot.price_rho {z : Hy Base} {n : V 3} (s : Spot z n) :
    AllJetAt puff 1 (fun y => rho y.1 (dir y)) z := by
  refine AllJetAt.congr ?_ s.crop
  intro k
  obtain ⟨C, hC, hp, h⟩ := jetAt_uniform puff (fun _ => True) (fun _ => k) fee
    (fun u y => charge (y, u)) (fun _ => z)
    (fun _ _ => s.charge_flat k)
  have hc : Ev (∀ u, ContDiffAt ℝ k charge (z, u)) := ev_forall.mpr fun _ => s.charge_cd _
  refine JetAt.of_bound (B := C * 4) (by aprice [hC]) ?_
  filter_upwards [h, hp, hc] with i hi hp hc
  refine ⟨contDiffAt_setIntegral_compact isCompact_Icc (fun u _ => hc u) (by simp),
    jnorm_le_iff.mpr (fun j hj => ?_)⟩
  rw [iteratedFDeriv_setIntegral_compact isCompact_Icc
    (fun u _ => (hc u).of_le (by exact_mod_cast hj))]
  have hi' : IntegrableOn fee (Icc (-1 : ℝ) 1) :=
    fee_continuous.continuousOn.integrableOn_compact isCompact_Icc
  refine (norm_integral_le_of_norm_le (hi'.const_mul C) ?_).trans ?_
  · refine .of_forall fun u => (iteratedFDeriv_le_jnorm hj).trans ((hi u trivial).2.trans ?_)
    exact le_of_eq (by rw [abs_of_pos (fee_pos _)])
  · rw [integral_const_mul]
    exact mul_le_mul_of_nonneg_left fee_total hp.le

theorem gloss (s : Source) : Gloss := by
  intro t n ht
  obtain ⟨n₀, hn⟩ := exists_near_of_compactSpace n
  exact Spot.price_rho (z := (t, n.1)) ⟨s, .of_forall (rad_eq_one.mpr n.2), ht,
    hn.map_nhds continuous_subtype_val.continuousAt⟩

end Slice

/-! ## Applying the launch hypotheses -/

open CEFE

omit [Request] [Design] in
theorem graph_split {f g k : ESU → Action.Phase} {p : ESU}
    (hf : CmAt ESU 1 f p) (hg : CmAt ESU 1 g p) (h : k =ᶠ[𝓝 p] f + g) :
    graph k p = graph f p + graph g p := by
  let A (v : ESU → Action.Phase) (z : ESU) := (v z).a
  have t : A k =ᶠ[𝓝 p] fun z => A f z + A g z := h.fun_comp _
  apply Prod.ext h.eq_of_nhds
  change connGrad (A k) p = connGrad (A f) p + connGrad (A g) p
  funext i j
  simp only [connGrad, ED₁, Pi.add_apply, Ederiv]
  have df : CmAt ESU 1 (A f) p := hf.fst
  have dg : CmAt ESU 1 (A g) p := hg.fst
  rw [frD_congr _ _ t, frD_add _ df dg, t.eq_of_nhds]
  have b (x y z : TAlg) : x.br (y+z) = x.br y + x.br z :=
    (plin% (TAlg.br x)).map_add y z
  simp only [Pi.add_apply, smul_add, b, sum4]
  abel

theorem source [Scene] [Dial] [Fleet] [Strip.Seed] [Stage] [Voyage] [Shot]
    [StageOK] [Primitive] [Basic] [Ribbon] (hc : Ev (control ∈ controlSet)) :
    Slice.Source where
  folds := Ribbon.folds hc
  split := by
    filter_upwards [Basic.valid, hc, StageOK.background] with _ h c b
    have u := h _ c
    intro p
    refine graph_split (((u.smooth.sub b.smooth) p).of_le (by simp))
      (((u.book.smooth.sub u.smooth) p).of_le (by simp)) ?_
    exact .of_forall fun _ => by simp only [Pi.add_apply, Pi.sub_apply]; abel
  blank := by
    filter_upwards [Basic.valid, hc, StageOK.background] with _ h c b
    have u := h _ c
    intro p t z
    have v := ((u.book.smooth.sub b.smooth) p).of_le (show 1 ≤ _ by simp)
    have hp : p.1 < time (-9) := t.trans (time_mono (by norm_num))
    rw [paper]
    refine add_left_cancel ((graph_split v v ?_).symm.trans (add_zero _).symm)
    have cont : Continuous ESU.z :=
      (continuous_apply 3).comp (continuous_subtype_val.comp continuous_snd)
    filter_upwards [continuousAt_fst.eventually (gt_mem_nhds hp),
      cont.continuousAt.eventually (lt_mem_nhds z)] with q hq hz
    rw [Pi.add_apply]
    simp only [u.old ⟨hq.le, hz.le⟩, sub_self, add_zero]

end

scoped[OAI.MathematicalPhysics.VacuumCollapse.SmoothBranching.Assembly.Main] attribute [instance]
  SmoothBranching.ADS.Front.Plate.indicator SmoothBranching.ADS.Front.Plate.lamp

end
end

end OAI.MathematicalPhysics.VacuumCollapse.SmoothBranching.ADS.Front.Plate
