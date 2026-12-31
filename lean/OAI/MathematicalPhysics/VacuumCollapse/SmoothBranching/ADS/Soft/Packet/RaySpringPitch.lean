module

public import Mathlib.Analysis.Real.Pi.Bounds
public import OAI.MathematicalPhysics.VacuumCollapse.SmoothBranching.ADS.Soft.Packet.RaySpringListen
public import OAI.MathematicalPhysics.VacuumCollapse.SmoothBranching.ADS.Soft.Geo.Pump
public import OAI.MathematicalPhysics.VacuumCollapse.SmoothBranching.ADS.Leak.Rays.CapsRaysGeometry
public import OAI.MathematicalPhysics.VacuumCollapse.SmoothBranching.ADS.WGeo.Mark
public import OAI.MathematicalPhysics.VacuumCollapse.SmoothBranching.ADS.WGeo.Ray.ShortAPI
public import OAI.MathematicalPhysics.VacuumCollapse.SmoothBranching.ADS.WGeo.PrismGaugeAPI
public import OAI.MathematicalPhysics.VacuumCollapse.SmoothBranching.ADS.WGeo.SeamSteps
public import OAI.MathematicalPhysics.VacuumCollapse.SmoothBranching.ADS.CommonEmptyDistance
public import OAI.MathematicalPhysics.VacuumCollapse.SmoothBranching.ADS.Soft.Calibration
import Mathlib.MeasureTheory.Group.Integral
import OAI.MathematicalPhysics.VacuumCollapse.SmoothBranching.ADS.VPrice

/-!
# Optical evaluation of angular forcing
-/

namespace OAI.MathematicalPhysics.VacuumCollapse.SmoothBranching.ADS.Soft.Packet

set_option genSizeOf false
set_option genInjectivity false
set_option autoImplicit false
set_option linter.unusedSectionVars false

@[expose] public section
noncomputable section

open scoped Extensions.Matrix

open RM Micro Years Ultra Action WGeo Null
open Matrix MeasureTheory
open scoped Real ContDiff Matrix.Norms.Elementwise
open scoped FastInstances FastInstances.Elementwise FastInstances.Normed

/-!
## Ray geometry for current readings

In the dyadic reading we may use the sky metric along rays from either pole
(instead of the circle metric). We gather the exact statements for these
launches: energy bounded from above; root covector with empty time
component; wall crossings controlled exactly by the zeros of cosine.

-/

section

open WGeo.Ray Reflection Filter
open scoped Topology
sb_fix_matrix

section
section
variable [FlowTheory] {g : Ray.Metric}

theorem rad_dist (x y : V 3) : rad x - rad y ≤ 2 * dist x y := by
  rw [dist_eq_norm]
  calc
    _ ≤ rad (x-y) := sub_le_iff_le_add.mpr (by simpa using rad_add_le (x-y) y)
    _ ≤ _ := (rad_le _).trans (mul_le_mul_of_nonneg_right (by rw [Real.sqrt_le_iff]; norm_num) (norm_nonneg _))

theorem short_rad {C : ℝ} (hg : Good g) (h : Estimates g 1 4 1 1 C 0.1)
    {a b : ℝ} (ht : |b-a| ≤ 4) {p : Point} (hp : p.2 ≠ 0) :
    rad (flow g .pos a b p).2 ≤ rad p.2 * 2 := by
  let q : Point := (p.1, dir p.2)
  have hu : rad q.2 = 1 := rad_dir hp
  have hq := rad_pos_iff.mp (hu.symm ▸ zero_lt_one)
  have hp' := rad_pos_iff.mpr hp
  have he := hg.flow_smul .pos a b hq hp'
  rw [show (q.1, rad p.2 • q.2) = p from Prod.ext rfl (rad_smul_dir _)] at he
  rw [he, rad_smul, abs_of_pos hp']
  apply mul_le_mul_of_nonneg_left _ hp'.le
  have hw : ‖(joint g .pos - joint empty .pos) (a, b, pack q)‖ ≤ 0.1 :=
    le_trans (norm_le_jnorm _ _ _) ((h.flow_err .pos).jet ⟨ht, band_pack hu⟩)
  simp only [Pi.sub_apply, joint, liftFlow_pack] at hw
  rw [pack_dist, flow_empty _ _ _ hq, max_le_iff] at hw
  linarith [rad_dist (flow g .pos a b q).2 q.2]

end

/-- Initial datum for a normal or mirror launch. -/
def punct (n : S2) (l : Bool) : Point := if l then (1, n.1) else (-1, -n.1)

theorem punct_rad (n l) : rad (punct n l).2 = 1 := by
  unfold punct; split
  · exact rad_eq_one.mpr n.2
  · rw [rad_neg]; exact rad_eq_one.mpr n.2

theorem punct_ne (n l) : (punct n l).2 ≠ 0 :=
  rad_pos_iff.mp (by rw [punct_rad]; exact zero_lt_one)

theorem mirror_punct (n l) : mirror (punct n l) = punct n (!l) := by
  have he : (-1:S3)⁻¹ = -1 := by
    have h := S3.mirror_mirror 1
    rw [S3.mirror, S3.mirror, inv_one] at h
    apply Subtype.ext
    change ↑((-1:S3)⁻¹) = -(↑(1:S3) : V 4)
    exact neg_eq_iff_eq_neg.mp (congrArg Subtype.val h)
  cases l <;> simp [mirror, punct, S3.mirror, he, S3.rotate_one, neg_mulVec]
  rw [S3.rotate_neg 1, S3.rotate_one, one_mulVec, neg_neg]
  exact ⟨Subtype.ext (neg_neg (↑(1:S3) : V 4)), rfl⟩

variable [Request] [Design] [Scene] [Yard] [Stage]

section
variable [UIdx]

/-- Ray in sky geometry. -/
def path (n : S2) (l : Bool) (t : ℝ) :=
  flow Yard.sky .pos 0 t (punct n l)

private theorem agrees (h : Yard.Setup) (p : ESU) (hp : |p.1| ≤ Yard.span) :
    Yard.dome p = Yard.sky p := by
  have he (q : ESU) (e : q.1 = p.1) : framed Yard.circle q = framed Yard.g q := by
    rw [framed, framed, h.agrees _ (by change |q.1| ≤ _; rwa [e])]
  unfold Yard.sky Yard.dome WGeo.doubled doubleAcross
  rw [he p rfl, he (ESU.mirror p) rfl]

/-- Active ray window. -/
structure Trail (s : ℝ) : Prop where
  good : Good Yard.sky
  mirror (y : ESU) : pull (Yard.sky (ESU.mirror y)) (ESU.mirrorRot y) = Yard.sky y
  metric (y : ESU) (ht : |y.1-s| ≤ 4) :
    solderMetric (bothSolder pump y) = Yard.sky y
  roots (n l t) (ht : |t-s| ≤ 4) :
    let p := path n l t
    flow Yard.dome .pos 0 t (punct n l) = p ∧
      rad p.2 ≤ 2 ∧
      |S3.z p.1| = |Real.cos t| ∧
      rootCov (Yard.sky (t, p.1)) .pos p.2 = vecT (-rad p.2) p.2

namespace Trail
variable [FlowTheory] {s : ℝ} (h : Trail s)
include h

theorem ne (n l t) : (path n l t).2 ≠ 0 :=
  h.good.flow_ne _ _ _ (punct_ne _ _)

theorem mate [GaugeTheory] (n l t) : path n (!l) t = Ray.mirror (path n l t) := by
  unfold path
  rw [← mirror_punct]
  exact h.good.flow_mirror h.good h.mirror _ _ _ (punct_ne _ _)

theorem regular (n l) : ContDiff ℝ 1 (fun t => pack (path n l t)) := by
  simp_rw [path, ← liftFlow_pack]
  exact contDiff_iff_contDiffAt.mpr fun t =>
    ContDiffAt.comp t (f := fun t => (0, t, pack (punct n l)))
      (h.good.cd_joint _ _ _ (pack_valid (punct_ne _ _)))
      (contDiffAt_const.prodMk (contDiffAt_id.prodMk contDiffAt_const))

theorem continuous (l) : Continuous (fun x : S2 × ℝ => path x.1 l x.2) := by
  have hc : Continuous (fun x : S2 × ℝ => pack (punct x.1 l)) := by
    cases l <;> dsimp [punct, pack] <;> fun_prop
  have hp : Continuous (fun x : S2 × ℝ => pack (path x.1 l x.2)) := by
    simp_rw [path, ← liftFlow_pack]
    refine continuous_iff_continuousAt.mpr fun x => ?_
    have hp :=
      ContinuousAt.comp (x := x) (g := joint Yard.sky .pos) (f := fun x => (0, x.2, pack (punct x.1 l)))
        (h.good.cd_joint _ _ _ (pack_valid (punct_ne _ _))).continuousAt
        (continuous_const.prodMk (continuous_snd.prodMk hc)).continuousAt
    exact hp
  have hx : Continuous (fun x : S2 × ℝ => (path x.1 l x.2).1) :=
    continuous_induced_rng.mpr hp.fst
  exact hx.prodMk hp.snd

end Trail

/-! ### Verification -/

open Leak.Rays

/-- Exact reading of position and covector. -/
private theorem exact_path (h : Aligned Yard.dome) (hs : Yard.Setup)
    (hd : Good Yard.dome)
    (n : S2) (l : Bool) (t : ℝ) :
    let p := flow Yard.dome .pos 0 t (punct n l)
    |S3.z p.1| = |Real.cos t| ∧
      rootCov (Yard.dome (t, p.1)) .pos p.2 = vecT (-rad p.2) p.2 := by
  intro p
  have hm : Leak.Rays.Mark (0, (punct n l).1) :=
    ⟨Real.sin_zero, by cases l; exact .inr rfl; exact .inl rfl⟩
  have hv : ∃ u : S2, dir p.2 = u.1 ∧ (p.1 = S3.polar t u ∨ p.1 = -S3.polar t u) := by
    simpa only [show Sense.pos.val = 1 from rfl, one_smul] using h.radial _ hm .pos _ (punct_ne n l) t

  obtain ⟨u, hv, he⟩ := hv
  constructor
  · rcases he with e|e
    · rw [e, S3.z_polar]
    · rw [e]
      change |-S3.z _| = _
      rw [abs_neg, S3.z_polar]
  have hr := (hd.reg (t, p.1)).rootCov_of_sign .pos (p := vecT (-1) u.1)
    (hs.circ.sheets_double t u _ he) (by rw [vecT_zero]; change (1:ℝ) * _ < _; norm_num)
  rw [space_vecT, ← hv] at hr
  nth_rw 1 [← rad_smul_dir p.2]
  rw [rootCov_smul _ _ (rad_nonneg _), ← hr, ← vecT_smul, mul_neg_one, rad_smul_dir]

private theorem energy [Pace] (hsigma : 0 ≤ sigma)
    {T L : ℝ} (h : Rates Yard.dome T L) {j : ℕ} (hj : date j ≤ T) (n l) :
    rad (flow Yard.dome .pos 0 (date j) (punct n l)).2 ≤ 1 := by
  have hd : 0 ≤ date j := by unfold date; positivity
  have hz : Yard.time 0 = 0 := by simp [Yard.time]
  have ht : Yard.time (2*j) = date j := by unfold Yard.time date; push_cast; ring
  have hi : |Yard.time 0| ≤ T := by rw [hz, abs_zero]; exact hd.trans hj
  have hk : |Yard.time (2*j)| ≤ T := by rwa [ht, abs_of_nonneg hd]
  have he := h.energy hi hk (by omega) _ (punct_ne n l)
  have ha := h.ray hi hk (punct n l).1 (by cases l; exact .inr rfl; exact .inl rfl)
    _ (punct_ne n l)
  rw [punct_rad, one_mul, hz, ht, sub_zero] at he
  rw [← hz, ← ht, ha]
  exact he.trans (Real.exp_le_one_iff.mpr (mul_nonpos_of_nonpos_of_nonneg
    (mul_nonpos_of_nonpos_of_nonneg (by norm_num) hsigma) hd))

end

open Leak.Rays
variable [FlowTheory] [Pace] [PaceOK] [YardOK] [YardOptics]
variable [Geo.Match] [RayShape] [ShortTheory]

theorem trail {j : Hy ℕ} (h : Ev (date j + 4 ≤ Yard.span)) :
    Ev (Trail (date j)) := by
  obtain ⟨q, hq⟩ := PaceOK.speed
  obtain ⟨_, _, hr⟩ := YardOptics.circ.rates
  obtain ⟨_, _, he⟩ := YardOptics.circ.close.short 4 1 1 zero_lt_one
  filter_upwards [hq, h, hr, he 0.1 (by norm_num), RayShape.align, Geo.Match.both,
    YardOK.setup, YardOptics.long.close.good, YardOptics.circ.close.good]
    with _ hv h hr he ha hm hs hg hd
  change ∀ y, bothMetric y = Yard.dome y at hm
  rw [funext hm] at ha
  have hj : 0 ≤ date j := by unfold date; positivity
  have hw t (ht : |t - date j| ≤ 4) : |t| ≤ Yard.span := by
    rw [abs_le] at ht ⊢; constructor <;> linarith
  refine ⟨hg, hs.long.mirror, fun y ht => (hm y).trans (agrees hs y (hw _ ht)), fun n l t ht => ?_⟩
  have heq : flow Yard.dome .pos 0 t (punct n l) = path n l t :=
    hd.flow_congr hg _ _ _ (punct_ne _ _) (fun a hat q => agrees hs _ <| by
      have h := abs_le.mp (hw t ht)
      change |a| ≤ _
      rcases Set.mem_uIcc.mp hat with h'|h' <;> rw [abs_le] <;> constructor <;> linarith)
  rw [← heq]
  dsimp only
  rw [← agrees hs _ (hw t ht)]

  refine ⟨rfl, ?_, exact_path ha hs hd _ _ _⟩
  rw [← hd.flow_comp _ _ (date j) _ (punct_ne _ _)]
  refine (short_rad hd he ht (hd.flow_ne _ _ _ (punct_ne _ _))).trans ?_
  refine mul_le_of_le_one_left (by norm_num) (energy ?_ hr (by linarith) _ _)
  exact (mul_nonneg M_pos.le (Real.rpow_nonneg d_pos.le _)).trans hv.1

end

/-! ### Integration across mirror crossings

We record two simple window estimates. The first is for integrating
a gauge derivative. The primitive returns nearly to itself a period
later, on the short transitions of the window; it can switch
pieces at the wall but is continuous there. The second permits an
error concentrated at the crossings.
-/

namespace Window

open Real Set Wave.WStable

theorem w_zero {t : ℝ} (h : 4 ≤ |t|) : w t = 0 := by
  rw [w]
  rcases le_max_iff.mp h with h|h
  · rw [smoothTransition.one_of_one_le (by linarith [pi_pos]),
        smoothTransition.one_of_one_le (by linarith [pi_lt_d2]), sub_self]
  · rw [smoothTransition.zero_of_nonpos (by linarith [pi_lt_d2]),
        smoothTransition.zero_of_nonpos (by linarith [pi_pos]), sub_self]

theorem w_bound (t : ℝ) : |w t| ≤ 1 := by
  rw [abs_of_nonneg (w_nonneg _), w]
  exact sub_le_iff_le_add.mpr ((smoothTransition.le_one _).trans
    (le_add_of_nonneg_right (smoothTransition.nonneg _)))

variable {s : ℝ}

/-- Wide time interval containing the support. -/
abbrev box (s : ℝ) := Icc (s-4) (s+4)

theorem mem {t : ℝ} : t ∈ box s ↔ |t-s| ≤ 4 := by
  rw [mem_Icc, abs_le]; constructor <;> intro <;> constructor <;> linarith

theorem w_off {t : ℝ} (ht : t ∉ box s) : w (t-s) = 0 :=
  w_zero (lt_of_not_ge (mt mem.mpr ht)).le

abbrev left (s : ℝ) := s - π / 2
abbrev right (s : ℝ) := s + π / 2

def Center (s : ℝ) : Prop := ∀ t, cos (t-s) = cos t

theorem date_center (j) : Center (date j) :=
  fun t => by rw [← cos_add_nat_mul_two_pi (t-date j) j, date, mul_comm _ (j:ℝ), sub_add_cancel]

theorem Center.layer (h : Center s) {t} (ht : t ∈ box s) :
    |t-left s| ≤ 10 * |cos t| ∨ |t-right s| ≤ 10 * |cos t| := by
  let x := |t-s| - π/2
  have e : |sin x| = |cos t| := by rw [sin_sub_pi_div_two, abs_neg, cos_abs, h]
  have aux (y : ℝ) (hy : |y| ≤ π/2) : |y| ≤ 1.58 * |sin y| := by
    have H := mul_abs_le_abs_sin hy
    rw [div_mul_eq_mul_div, div_le_iff₀ pi_pos] at H
    linarith [mul_le_mul_of_nonneg_left pi_lt_d2.le (abs_nonneg (sin y)), abs_nonneg (sin y)]
  have hx : |x| ≤ 10 * |cos t| := by
    rw [← e]
    have hxx : x = |t-s| - π/2 := rfl
    by_cases ha : π/2 < x
    · have hx : |π-x| ≤ π/2 := by rw [abs_le]; constructor <;> linarith [pi_gt_three, mem.mp ht]
      have H := aux _ hx
      rw [sin_pi_sub] at H
      rw [abs_of_pos (show 0<x by linarith [pi_pos])]
      linarith [le_abs_self (π-x), pi_gt_three, mem.mp ht]
    · exact (aux x (abs_le.mpr ⟨by linarith [abs_nonneg (t-s)], le_of_not_gt ha⟩)).trans
        (by gcongr; norm_num)

  dsimp only [x] at hx
  rcases le_total 0 (t-s) with h|h
  · right; rwa [right, sub_add_eq_sub_sub, ← abs_of_nonneg h]
  · left; rwa [left, ← abs_neg (t-_), show -(t - (s - π/2)) = -(t-s) - π/2 by ring, ← abs_of_nonpos h]

theorem Center.cross (h : Center s) {t} (ht : t ∈ box s) (hl : t ≠ left s)
    (hr : t ≠ right s) : cos t ≠ 0 := by
  intro e
  have h := h.layer ht
  rw [e, abs_zero, mul_zero, abs_nonpos_iff, abs_nonpos_iff, sub_eq_zero, sub_eq_zero] at h
  exact h.elim hl hr

section FTC
variable {a b : ℝ} {f g : ℝ → ℝ}

private def Ribbon (a b : ℝ) (f g : ℝ → ℝ) :=
  ∫ t in a..b, g t = f b - f a

private theorem cut (hi : IntegrableOn g (Icc a b)) {t : ℝ} (ht : t ∈ Icc a b)
    (hl : Ribbon a t f g) (hr : Ribbon t b f g) : Ribbon a b f g := by
  have int {c d} (hc : a ≤ c) (h : c ≤ d) (hd : d ≤ b) : IntervalIntegrable g volume c d := by
    rw [intervalIntegrable_iff_integrableOn_Icc_of_le h]
    exact hi.mono_set (Icc_subset_Icc hc hd)
  rw [Ribbon, ← intervalIntegral.integral_add_adjacent_intervals (int le_rfl ht.1 ht.2)
    (int ht.1 ht.2 le_rfl), hl, hr]
  ring

private theorem ftc (hs : Center s) (hi : IntegrableOn g (box s)) (hc : ContinuousOn f (box s))
    (hd : ∀ t ∈ box s, cos t ≠ 0 → HasDerivAt f (g t) t) :
    ∫ t in box s, g t = f (s+4) - f (s-4) := by
  have step {a b} (ha : s-4 ≤ a) (hab : a ≤ b) (hb : b ≤ s+4)
      (hh : ∀ t, a < t → t < b → t ≠ left s ∧ t ≠ right s) : Ribbon a b f g := by
    have h := Icc_subset_Icc ha hb
    exact intervalIntegral.integral_eq_sub_of_hasDerivAt_of_le hab (hc.mono h) (fun t ht =>
      let hv := h (Ioo_subset_Icc_self ht)
      hd t hv (hs.cross hv (hh _ ht.1 ht.2).1 (hh _ ht.1 ht.2).2))

      ((intervalIntegrable_iff_integrableOn_Icc_of_le hab).mpr (hi.mono_set h))
  have hl : s-4 ≤ left s := by unfold left; linarith [pi_lt_d2]
  have hm : left s ≤ right s := by unfold left right; linarith [pi_pos]
  have hr : right s ≤ s+4 := by unfold right; linarith [pi_lt_d2]
  rw [box, integral_Icc_eq_integral_Ioc, ← intervalIntegral.integral_of_le (by linarith)]
  exact cut hi ⟨hl, hm.trans hr⟩
    (step le_rfl hl (hm.trans hr) (fun _ _ h => ⟨h.ne, (h.trans_le hm).ne⟩))
    (cut (hi.mono_set (Icc_subset_Icc hl le_rfl)) ⟨hm, hr⟩
      (step hl hm hr (fun _ h g => ⟨h.ne', g.ne⟩))
      (step (hl.trans hm) hr le_rfl (fun _ h _ => ⟨(hm.trans_lt h).ne', h.ne'⟩)))

end FTC

/-- Ramp for the left transition of the window. -/
private def rise (s t : ℝ) := smoothTransition (t-s + π + 1/2)

private theorem rise_cd (s) : ContDiff ℝ ∞ (rise s) := by unfold rise; fun_prop

private theorem rise_pos (s t) : 0 ≤ deriv (rise s) t :=
  Monotone.deriv_nonneg (fun _ _ h => smoothTransition.monotone (by linarith))

private theorem rise_der (s t) : HasDerivAt (rise s) (deriv (rise s) t) t :=
  ((rise_cd s).differentiable (by simp)).differentiableAt.hasDerivAt

private theorem rise_nonzero {t} (h : deriv (rise s) t ≠ 0) :
    |t-s+π| ≤ 1/2 := by
  rw [abs_le]
  constructor
  · by_contra! ht
    have e : rise s =ᶠ[𝓝 t] fun _ => 0 := by
      filter_upwards [gt_mem_nhds (show t < s - π - 1/2 by linarith)] with u hu
      exact smoothTransition.zero_of_nonpos (by linarith)
    exact h (e.deriv_eq.trans (deriv_const _ _))
  · by_contra! ht
    have e : rise s =ᶠ[𝓝 t] fun _ => 1 := by
      filter_upwards [lt_mem_nhds (show s - π + 1/2 < t by linarith)] with u hu
      exact smoothTransition.one_of_one_le (by linarith)
    exact h (e.deriv_eq.trans (deriv_const _ _))

theorem step_box {t} (h : |t-s+π| ≤ 1/2) : t ∈ box s ∧ t + 2*π ∈ box s := by
  rw [abs_le] at h
  constructor <;> rw [mem, abs_le] <;> constructor <;> linarith [pi_pos, pi_lt_d2]

private theorem w_der (s t) : HasDerivAt (fun t => w (t-s))
    (deriv (rise s) t - deriv (rise s) (t-2*π)) t := by
  have e : (fun t => w (t-s)) = fun t => rise s t - rise s (t-2*π) := by
    funext t; rw [w, rise, rise, show t-2*π-s+π=t-s-π by ring]
  rw [e]
  exact (rise_der s t).sub ((rise_der s _).comp_sub_const _ _)

/-- Cancellation of a piecewise derivative. -/
theorem Center.cancel (h : Center s) {D D' : ℝ → ℝ} (hc : Continuous D)
    (hi : IntegrableOn D' (box s))
    (hd : ∀ t ∈ box s, cos t ≠ 0 → HasDerivAt D (D' t) t)
    {B : ℝ} (hs : ∀ t, |t-s+π| ≤ 1/2 → |D (t+2*π) - D t| ≤ B) :
    |∫ t in box s, w (t-s) * D' t| ≤ B := by
  let r := deriv (rise s)
  have cr : Continuous r := (rise_cd s).continuous_deriv (by simp)
  have ir : IntegrableOn r (box s) := cr.continuousOn.integrableOn_compact isCompact_Icc
  have one : ∫ t in box s, r t = 1 := by
    rw [ftc h ir (rise_cd s).continuous.continuousOn (fun _ _ _ => rise_der ..),
      rise, rise, smoothTransition.one_of_one_le (by linarith [pi_pos]),
      smoothTransition.zero_of_nonpos (by linarith [pi_lt_d2]), sub_zero]
  have i1 : IntegrableOn (fun t => r t * D t) (box s) :=
    (cr.mul hc).continuousOn.integrableOn_compact isCompact_Icc
  have i2 : IntegrableOn (fun t => r (t-2*π) * D t) (box s) :=
    ((cr.comp (continuous_id.sub continuous_const)).mul hc).continuousOn.integrableOn_compact isCompact_Icc
  have cw : Continuous (fun t => w (t-s)) := smooth_w.continuous.comp (continuous_id.sub continuous_const)
  have i3 := hi.continuousOn_mul cw.continuousOn isCompact_Icc

  have H := ftc h (((i1.sub i2).add i3) : IntegrableOn
      (fun t => (r t * D t - r (t-2*π) * D t) + w (t-s) * D' t) (box s))
    ((cw.mul hc).continuousOn)
    (fun t ht he => by rw [← sub_mul]; exact (w_der s t).mul (hd _ ht he))
  dsimp only [Pi.mul_apply] at H
  have ii : IntegrableOn (fun t => r t * D t - r (t-2*π) * D t) (box s) := i1.sub i2
  rw [integral_add ii i3, integral_sub i1 i2,
    w_zero (by rw [add_sub_cancel_left]; norm_num), w_zero (by rw [sub_right_comm]; norm_num),
    zero_mul, zero_mul, sub_zero, ← neg_eq_iff_add_eq_zero, neg_sub] at H
  rw [← H]
  have e : ∫ t in box s, r (t-2*π) * D t = ∫ t in box s, r t * D (t+2*π) := by
    rw [setIntegral_eq_integral_of_forall_compl_eq_zero (fun t ht => by
      have : r (t-2*π) = 0 := by
        by_contra hx
        exact ht (by simpa using (step_box (rise_nonzero hx)).2)
      rw [this, zero_mul]),
      setIntegral_eq_integral_of_forall_compl_eq_zero (fun t ht => by
        rw [show r t = 0 from by by_contra hx; exact ht (step_box (rise_nonzero hx)).1, zero_mul])]

    rw [← integral_add_right_eq_self _ (2*π)]
    simp_rw [add_sub_cancel_right]
  have i4 : IntegrableOn (fun t => r t * D (t+2*π)) (box s) :=
    (cr.mul (hc.comp (continuous_id.add continuous_const))).continuousOn.integrableOn_compact isCompact_Icc
  rw [e, ← integral_sub i4 i1]
  have e' : ∫ t in box s, r t * B = B := by rw [integral_mul_const, one, one_mul]
  refine le_trans ?_ e'.le
  rw [← Real.norm_eq_abs]
  apply norm_integral_le_of_norm_le (ir.mul_const B)
  refine Eventually.of_forall fun t => ?_
  rw [← mul_sub, norm_mul, Real.norm_of_nonneg (show 0 ≤ r t from rise_pos s t)]
  by_cases h : r t = 0
  · rw [h, zero_mul, zero_mul]
  · exact mul_le_mul_of_nonneg_left (hs _ (rise_nonzero h)) (rise_pos s t)

theorem Center.ae (h : Center s) : ∀ᵐ t ∂(volume.restrict (box s)), t ∈ box s ∧ cos t ≠ 0 := by
  have hn (a : ℝ) : ∀ᵐ t ∂(volume.restrict (box s)), t ≠ a :=
    ae_restrict_of_ae (by rw [ae_iff]; simp)
  filter_upwards [ae_restrict_mem measurableSet_Icc, hn (left s), hn (right s)] with t ht hl hr
  exact ⟨ht, h.cross ht hl hr⟩

private def rect (a r v : ℝ) :=
  (Icc (a-r) (a+r)).indicator fun _ => v

private theorem rect_i (a r v : ℝ) : Integrable (rect a r v) :=
  (integrable_indicator_iff measurableSet_Icc).mpr (continuousOn_const.integrableOn_compact isCompact_Icc)

private theorem rect_int (a r v : ℝ) (hr : 0 ≤ r) :
    ∫ t, rect a r v t = 2 * r * v := by
  rw [rect, integral_indicator measurableSet_Icc, integral_Icc_eq_integral_Ioc,
    ← intervalIntegral.integral_of_le (by linarith), intervalIntegral.integral_const,
    smul_eq_mul]
  ring

theorem Center.bound (h : Center s) {δ A B : ℝ} (hd : 0 ≤ δ) (ha : 0 ≤ A) (hb : 0 ≤ B)
    {f : ℝ → ℂ} (hf : ∀ t ∈ box s, cos t ≠ 0 → ‖f t‖ ≤ if δ ≤ |cos t| then A else B) :
    ‖∫ t in box s, f t‖ ≤ 8*A + 40*δ*B := by
  let u := rect s 4 A
  let v := rect (left s) (10*δ) B
  let w := rect (right s) (10*δ) B

  have iu : Integrable u := rect_i ..
  have iv : Integrable v := rect_i ..
  have iw : Integrable w := rect_i ..
  have ivw : Integrable (fun t => v t + w t) := iv.add iw
  have hi : Integrable (fun t => u t + (v t + w t)) := iu.add ivw
  have nu t : 0 ≤ u t := indicator_nonneg (fun _ _ => ha) _
  have nv t : 0 ≤ v t := indicator_nonneg (fun _ _ => hb) _
  have nw t : 0 ≤ w t := indicator_nonneg (fun _ _ => hb) _
  refine le_trans (norm_integral_le_of_norm_le hi.integrableOn ?_) ?_
  · filter_upwards [h.ae] with t ht
    rw [show u t = A from indicator_of_mem ht.1 _]
    refine (hf t ht.1 ht.2).trans ?_
    split
    · linarith [nv t, nw t]
    · rename_i he
      have eq (a) (hat : |t-a| ≤ 10*|cos t|) : rect a (10*δ) B t = B :=
        indicator_of_mem (mem_Icc.mpr (by rw [abs_le] at hat; constructor <;> linarith)) _
      rcases h.layer ht.1 with hl|hr
      · rw [show v t = B from eq _ hl]; linarith [nw t]
      · rw [show w t = B from eq _ hr]; linarith [nv t]
  · refine (setIntegral_le_integral hi (Eventually.of_forall fun t => add_nonneg (nu t)
      (add_nonneg (nv t) (nw t)))).trans_eq ?_
    rw [integral_add iu ivw, integral_add iv iw, rect_int, rect_int, rect_int]
    · ring
    all_goals positivity

end Window

end

/-!
## Optical gauge cancellation

Relate the dyadic response heard on a ray to the Jacobi-mode
measurement in yard gauge, integrating out a pure-gauge term.
See ADS Ysoft.
-/

section

open WGeo.Ray Filter Reflection Window Wave.WStable
open scoped Topology
sb_fix_matrix

variable [Request] [Design] [Scene] [Yard] [Stage]

section Echo
variable [UIdx]

def site (n : S2) (l : Bool) (t : ℝ) : ESU := (t, (path n l t).1)

def pole (n : S2) (t : ℝ) : Bool :=
  if 0 ≤ ESU.z (site n true t) then true else false

def cov (n : S2) (l : Bool) (t : ℝ) :=
  rootCov (Yard.sky (site n l t)) .pos (path n l t).2

def ghost (ψ : ℝ → ESU → ESU) (n : S2) (l : Bool) (t : ℝ) : ℝ :=
  cov n l t ⬝ᵥ shiftX ψ (site n l t)

def echo (ψ : ℝ → ESU → ESU) (n : S2) (t : ℝ) :=
  ghost ψ n (pole n t) t

def echoSlope (ψ : ℝ → ESU → ESU) (n : S2) (t : ℝ) :=
  deriv (ghost ψ n (pole n t)) t

variable [FlowTheory] {s : ℝ} (h : Trail s) (n : S2)
include h

namespace Trail
open SmoothBranching.Extensions

theorem path_cont (l) : Continuous (path n l) :=
  (h.continuous l).comp (continuous_const.prodMk continuous_id)

theorem site_cont (l) : Continuous (site n l) :=
  continuous_id.prodMk (h.path_cont n l).fst

theorem z_cont (l) : Continuous (fun t => ESU.z (site n l t)) :=
  (ESU.cm_z (k := 1)).continuous.comp (h.site_cont n l)

theorem site_regular (l) : ContDiff ℝ 1 (fun t => incl (site n l t)) :=
  contDiff_id.prodMk (h.regular n l).fst

theorem sky_regular (l) : ContDiff ℝ 1 (fun t => Yard.sky (site n l t)) := by
  simp_rw [← fun y => lift_incl Yard.sky y]
  refine contDiff_iff_contDiffAt.mpr fun t => ?_
  exact ((h.good.cd _ (incl_ne _)).of_le (by norm_num)).comp (f := fun t => incl (site n l t))
    (g := Ray.lift Yard.sky) t (h.site_regular n l).contDiffAt

theorem cov_regular (l) : ContDiff ℝ 1 (cov n l) :=
  contDiff_iff_contDiffAt.mpr fun _ =>
    RootOpen.cd_rootCov (u := fun t => (path n l t).2) ((h.good.reg _).base)
      _ (h.sky_regular n l).contDiffAt (h.regular n l).snd.contDiffAt (h.ne n l _)

theorem z_cos {t} (ht : t ∈ box s) (l) :
    |ESU.z (site n l t)| = |Real.cos t| :=
  (h.roots n l t (Window.mem.mp ht)).2.2.1

variable [GaugeTheory]

theorem site_mirror (l t) : site n (!l) t = ESU.mirror (site n l t) := by
  rw [site, h.mate]
  rfl

theorem z_flip (l t) : ESU.z (site n (!l) t) = -ESU.z (site n l t) := by
  rw [h.site_mirror, ESU.z_mirror]

theorem z_pole {t} (ht : t ∈ box s) :
    ESU.z (site n (pole n t) t) = |Real.cos t| := by
  rw [pole, ← h.z_cos n ht true]
  split
  · exact (abs_of_nonneg ‹_›).symm
  · rename_i hn
    rw [abs_of_neg (lt_of_not_ge hn)]
    exact h.z_flip n true _

theorem north {t} (ht : t ∈ box s) (he : Real.cos t ≠ 0) :
    0 < ESU.z (site n (pole n t) t) := by rw [h.z_pole n ht]; exact abs_pos.mpr he

theorem eq_pole {l t} (hn : 0 < ESU.z (site n l t)) : pole n t = l := by
  cases l
  · have : ESU.z (site n true t) < 0 := (h.z_flip n false _).trans_lt (neg_neg_of_pos hn)
    rw [pole, ite_eq_right this.not_ge]
  · rw [pole, ite_eq_left hn.le]

theorem branch {t} (ht : t ∈ box s) (he : Real.cos t ≠ 0) :
    ∀ᶠ a in 𝓝 t, pole n a = pole n t := by
  have hn := h.north n ht he
  exact ((h.z_cont n _).continuousAt.eventually (lt_mem_nhds hn)).mono fun _ => h.eq_pole n

theorem pole_integral {f : Bool → ℝ → ℝ}
    (hc : ∀ l, Continuous (f l)) :
    IntegrableOn (fun t => f (pole n t) t) (box s) := by
  let A := {t | 0 ≤ ESU.z (site n true t)}
  have ha : MeasurableSet A := (isClosed_le continuous_const (h.z_cont n _)).measurableSet
  have hi (l) : IntegrableOn (f l) (box s) := (hc l).continuousOn.integrableOn_compact isCompact_Icc
  classical
  have : (fun t => f (pole n t) t) = A.piecewise (f true) (f false) := by
    funext t; simp only [pole, A, Set.piecewise, Set.mem_ofPred_eq]; split <;> rfl
  rw [this]
  exact Integrable.piecewise ha (hi true).integrable.integrableOn (hi false).integrable.integrableOn

variable [Lumen] {u : ESU → Phase} {i : Cal} {c : ℂ} {ψ : ℝ → ESU → ESU}
    (g : Glow s i c u ψ)
include g

theorem ghost_regular (l) : ContDiff ℝ 1 (ghost ψ n l) := by
  have hv : ContDiff ℝ 1 (fun t => shiftX ψ (site n l t)) := by
    simp_rw [← fun y => lift_incl (shiftX ψ) y]
    refine contDiff_iff_contDiffAt.mpr fun t => ?_
    exact (cd_lift_incl (g.vector.cmAt.of_le (by norm_num))).comp
      (f := fun t => incl (site n l t)) (g := Ray.lift (shiftX ψ)) t (h.site_regular n l).contDiffAt
  exact (h.cov_regular n l).dotProduct hv

theorem echo_cont : Continuous (echo ψ n) := by
  have e : echo ψ n = fun t => if 0 ≤ ESU.z (site n true t)
      then ghost ψ n true t else ghost ψ n false t := by
    funext t; rw [echo, pole]; split <;> rfl
  rw [e]
  refine (h.ghost_regular n g true).continuous.if_le
    (h.ghost_regular n g false).continuous continuous_const (h.z_cont n _) (fun t hz => ?_)
  have hz' : ESU.z (site n false t) = 0 := (h.z_flip n true t).trans (by rw [← hz, neg_zero])
  rw [ghost, ghost, g.wall _ hz.symm, g.wall _ hz', dotProduct_zero, dotProduct_zero]

theorem echo_int : IntegrableOn (echoSlope ψ n) (box s) :=
  h.pole_integral n fun l => (h.ghost_regular n g l).continuous_deriv le_rfl

theorem echo_der (t) (ht : t ∈ box s) (he : Real.cos t ≠ 0) :
    HasDerivAt (echo ψ n) (echoSlope ψ n t) t := by
  have hd := ((h.ghost_regular n g (pole n t)).differentiable one_ne_zero t).hasDerivAt
  exact hd.congr_of_eventuallyEq ((h.branch n ht he).mono fun _ hh => by rw [echo, hh])

end Trail
end Echo

/-! ### Recurrence -/
variable [FlowTheory] [GaugeTheory] [Lumen]

section
variable [UIdx]

abbrev eps := M ^ (0.85 : ℝ)
abbrev cap := M ^ (-0.03 : ℝ)

/-- Recurrence and numerical margins used in reading an echo. -/
structure Delay (s : ℝ) : Prop where
  center : Center s
  size : 4 ≤ d⁻¹
  loop (t : ℝ) (ht : t ∈ box s) (x : Ray.Point) : rad x.2 = 1 →
    ‖pack (flow Yard.sky .pos t (t+2*π) x) - pack x‖ ≤ eps
  small : eps ≤ 0.01
  finish (a b x y : V 4) : ‖a‖ ≤ 2 → ‖a-b‖ ≤ 4*eps → ‖y‖ ≤ cap →
    ‖x-y‖ ≤ 9*cap*eps + eps → |a ⬝ᵥ x - b ⬝ᵥ y| ≤ M ^ (0.78 : ℝ)

namespace Trail
variable {s : ℝ} (h : Trail s) (n : S2)
include h

theorem cov_bound {t} (ht : t ∈ box s) (l) : ‖cov n l t‖ ≤ 2 := by
  obtain ⟨_, hp, _, he⟩ := h.roots n l t (Window.mem.mp ht)
  rw [cov, site, he]
  refine (pi_norm_le_iff_of_nonneg (by norm_num)).mpr fun i => ?_
  cases i using Fin.cases
  · rwa [vecT_zero, norm_neg, Real.norm_of_nonneg (rad_nonneg _)]
  · rw [vecT_succ]
    exact (norm_le_pi_norm _ _).trans ((norm_le_rad _).trans hp)

variable (b : Delay s)
include b

private theorem path_step {t} (ht : t ∈ box s) (l) :
    let p := path n l t
    let q := path n l (t+2*π)
    dist q.1 p.1 ≤ eps ∧ dist q.2 p.2 ≤ 2*eps := by
  intro p q
  let x : Ray.Point := (p.1, dir p.2)
  have hp : p.2 ≠ 0 := h.ne _ _ _
  have hr := rad_pos_iff.mpr hp
  have hx : rad x.2 = 1 := rad_dir hp
  let y := flow Yard.sky .pos t (t+2*π) x
  have e : q = (y.1, rad p.2 • y.2) := by
    dsimp only [y]
    rw [← h.good.flow_smul _ _ _ (rad_pos_iff.mp (hx.symm ▸ zero_lt_one)) hr,
      show (x.1, rad p.2 • x.2) = p from Prod.ext rfl (rad_smul_dir _)]
    exact (h.good.flow_comp _ _ _ _ (punct_ne n l)).symm
  obtain ⟨h1, h2⟩ : dist y.1 x.1 ≤ eps ∧ dist y.2 x.2 ≤ eps :=
    max_le_iff.mp (pack_dist y x ▸ b.loop t ht x hx)
  rw [e]
  refine ⟨h1, ?_⟩
  calc
    dist (rad p.2 • y.2) p.2 = _ := congrArg _ (show p.2 = rad p.2 • x.2 from (rad_smul_dir _).symm)
    _ ≤ 2*eps := by
      rw [dist_smul₀, Real.norm_of_nonneg hr.le]
      exact mul_le_mul (h.roots n l t (Window.mem.mp ht)).2.1 h2 dist_nonneg (by norm_num)

private theorem cov_step {t} (ht : t ∈ box s) (hu : t+2*π ∈ box s) (l) :
    ‖cov n l (t+2*π) - cov n l t‖ ≤ 4*eps := by
  have he := (h.path_step n b ht l).2
  rw [cov, cov, site, site,
    (h.roots _ _ _ (Window.mem.mp ht)).2.2.2, (h.roots _ _ _ (Window.mem.mp hu)).2.2.2]
  generalize (path n l t).2 = x, (path n l (t+2*π)).2 = y at he ⊢
  refine (pi_norm_le_iff_of_nonneg (by linarith [dist_nonneg (x := y) (y := x)])).mpr fun i => ?_
  rw [Pi.sub_apply]
  cases i using Fin.cases
  · rw [vecT_zero, vecT_zero, neg_sub_neg, Real.norm_eq_abs, abs_sub_le_iff]
    have hv := rad_dist x y
    rw [dist_comm] at hv
    constructor <;> linarith [rad_dist y x]
  · rw [vecT_succ, vecT_succ, ← Pi.sub_apply]
    rw [dist_eq_norm] at he
    exact (norm_le_pi_norm _ _).trans (by linarith [norm_nonneg (y-x)])

variable {i : Cal} {c : ℂ} {u : ESU → Phase} {ψ : ℝ → ESU → ESU}

theorem echo_step (g : Glow s i c u ψ) (t) (ht : |t-s+π| ≤ 1/2) :
    |echo ψ n (t+2*π) - echo ψ n t| ≤ M ^ (0.78 : ℝ) := by
  obtain ⟨ht', hu⟩ := step_box ht
  let l := pole n t
  let p := site n l t
  let q := site n l (t+2*π)
  have hw : dist q.2 p.2 ≤ eps := (h.path_step n b ht' l).1
  have hp : 0.02 < ESU.z p := by
    unfold p l
    rw [h.z_pole n ht']
    rw [abs_le] at ht
    rcases b.center.layer ht' with h|h
    · rw [abs_le, left] at h; linarith [Real.pi_gt_three]
    · rw [abs_le, right] at h; linarith [Real.pi_gt_three]
  have hp' : p ∈ ESU.half := (lt_trans (by norm_num) hp).le
  have hq : 0 < ESU.z q := by
    have hx : |ESU.z q - ESU.z p| ≤ dist q.2 p.2 :=
      (dist_le_pi_dist q.2.val p.2.val 3)
    rw [abs_le] at hx; linarith [b.small]
  have hv : |p.1-s| ≤ d⁻¹ := (Window.mem.mp ht').trans b.size
  rw [echo, echo, h.eq_pole n (l := l) hq]
  refine b.finish _ _ _ _ (h.cov_bound n hu l) (h.cov_step n b ht' hu l)
    (g.size p hp' hv [] (by decide)) ?_
  let r : ESU := (t+2*π, p.2)
  refine (norm_sub_le_norm_sub_add_norm_sub _ (shiftX ψ r) _).trans
    (add_le_add ?_ (g.step p hp' hv))

  have hw' : dist q r ≤ eps := by
    rw [Prod.dist_eq, show q.1 = r.1 from rfl, dist_self]
    exact max_le (dist_nonneg.trans hw) hw
  rw [← dist_eq_norm]
  refine le_trans ?_ (mul_le_mul_of_nonneg_left hw' (mul_nonneg (by norm_num)
    (Real.rpow_nonneg M_pos.le _)))
  refine ESU.dist_le_of_Ederiv_half (p := q) hq.le (show r ∈ ESU.half from hp')
    (fun _ _ _ _ => g.vector.cmAt.of_le (by norm_num)) ?_
  intro x hx hxt _ j
  refine g.size x hx ?_ [j] (by simp)
  rw [show r.1 = q.1 from rfl, Set.uIcc_self, Set.mem_singleton_iff] at hxt
  rw [hxt]; exact (Window.mem.mp hu).trans b.size

end Trail
end

theorem delay [Calibration] {j : Hy ℕ} (h : Ev (date j + 4 ≤ Yard.span)) :
    Ev (Delay (date j)) := by
  have hv : Ev (4 ≤ d⁻¹) := by price []
  have hr : Ev (Yard.span ≤ Yard.reach/2) := by unfold Yard.span Yard.reach; price []
  have hs : Ev (eps ≤ 0.01) := by unfold eps; price []
  have he : Ev (∀ a b x y : V 4, ‖a‖ ≤ 2 → ‖a-b‖ ≤ 4*eps → ‖y‖ ≤ cap →
      ‖x-y‖ ≤ 9*cap*eps + eps → |a ⬝ᵥ x - b ⬝ᵥ y| ≤ M ^ (0.78 : ℝ)) := by
    unfold eps cap
    refine ev_forall.mpr fun a => ev_forall.mpr fun b => ev_forall.mpr fun x => ev_forall.mpr fun y =>
      ev_imp.mpr fun ha => ev_imp.mpr fun hb => ev_imp.mpr fun hy => ev_imp.mpr fun hx => ?_

    have hh : Ev (‖a ⬝ᵥ (x-y) + (a-b) ⬝ᵥ y‖ ≤ M ^ (0.78 : ℝ)) := by vprice [ha, hb, hy, hx]
    simpa [dotProduct_sub, sub_dotProduct] using hh
  filter_upwards [h, hv, hr, hs, he, Calibration.loop] with _ h hv hr hs he hl
  refine ⟨date_center _, hv, fun t ht => hl t ?_, hs, he⟩
  rw [Window.mem, abs_le] at ht
  have : 0 ≤ date j := by unfold date; positivity
  rw [abs_le]; constructor <;> linarith

/-! ### Metric readings -/

section
omit [Request] [Design] [Scene] [Yard] [Stage] [FlowTheory] [GaugeTheory] [Lumen]

theorem invisible {G : Mat 4 4} (hg : RootReg G) (ξ : V 3) :
    readReal G .pos ξ G = 0 := by
  unfold readReal rootVec
  dsimp only
  rw [mulVec_mulVec, mul_nonsing_inv _ (isUnit_iff_ne_zero.mpr hg.det_ne),
    one_mulVec, dotProduct_comm, ← rootVec, hg.null, zero_div]

theorem reflect_read [ReflectionAPI] {G G' : Mat 4 4} {q : S3}
    (hg : pull G' (rot4 q) = G)
    (ξ : V 3) (A : Mat 4 4) :
    readReal G .pos ξ (pull A (rot4 q)) = readReal G' .pos (rot q *ᵥ ξ) A := by
  have ho := ReflectionAPI.rot4_orth' q
  have e : G' = rot4 q * G * (rot4 q)ᵀ := by
    rw [←hg, pull, Matrix.mul_assoc (rot4 q) _ _]
    rw [Matrix.mul_assoc _ (rot4 q), ho, Matrix.mul_one,
      ← Matrix.mul_assoc, ho, Matrix.one_mul]
  rw [e]
  unfold readReal
  dsimp only
  rw [rootVec_rot _ _ (ReflectionAPI.rot4_orth q) (rot_act q), rot_time _ _ (rot_act q)]
  rw [pull, Matrix.mul_assoc, ← mulVec_mulVec, dotProduct_mulVec,
    ← mulVec_transpose, transpose_transpose, mulVec_mulVec]

end

section
variable [ReflectionAPI] [GaugeBridge] [UIdx]

/-- Reading on the northern segment. -/
def aimed (u : ESU → Phase) (n : S2) (t : ℝ) : ℝ :=
  target u t (path n (pole n t) t)

namespace Trail
variable {s : ℝ} (h : Trail s) (n : S2)
include h

theorem mirror_jade (J : Rep) (t) :
    readReal (Yard.sky (site n true t)) .pos (path n true t).2
      (WGeo.doubled J (site n true t)) =
    readReal (Yard.sky (site n (pole n t) t)) .pos (path n (pole n t) t).2
      (framed J (site n (pole n t) t)) := by
  rw [WGeo.doubled, doubleAcross, pole]
  split
  · rfl
  rw [show false = (!true) from rfl, h.site_mirror, h.mate]
  exact reflect_read (q := (site n true t).2) (h.mirror (site n true t)) _ _

variable {i : Cal} {c : ℂ} {u : ESU → Phase} {ψ : ℝ → ESU → ESU}
    (b : Delay s) (g : Glow s i c u ψ)

include g in
theorem slope_read (t) :
    echoSlope ψ n t =
    readReal (Yard.sky (site n (pole n t) t)) .pos (path n (pole n t) t).2
      (shiftMetric Yard.sky ψ (site n (pole n t) t)) :=
  (GaugeBridge.infinitesimal h.good (ψ := ψ) 0 t (punct_ne n (pole n t))
    (g.smooth.cdAt.of_le (by decide)) (by rw [g.zero])).deriv

include b g in
theorem jade_read (t) (ht : t ∈ box s) (he : Real.cos t ≠ 0) :
    readReal (Yard.sky (site n true t)) .pos (path n true t).2
      (WGeo.doubled (loupe.jade s i c) (site n true t)) =
    aimed u n t - echoSlope ψ n t := by
  let p := site n (pole n t) t
  have hn := h.north n ht he
  have ht' : |p.1-s| ≤ 4 := Window.mem.mp ht
  obtain ⟨a, ha⟩ := g.metric p hn (ht'.trans b.size)
  rw [h.mirror_jade, h.slope_read n g, aimed, target]
  change _ = readReal (solderMetric (bothSolder pump p)) _ _
    (solderVar (bothSolder pump p) (legPart (u p).a)) - _
  rw [h.metric p ht', bothSolder, ite_eq_left hn.le, ha, readReal_add, readReal_add,
    (linear_read ..).map_smul, invisible (h.good.reg p), smul_zero, add_zero, add_sub_cancel_right]

include b g in
theorem test_echo :
    loupe.testOne s n i c = ∫ t in box s, w (t-s) * (aimed u n t - echoSlope ψ n t) := by
  rw [Loupe.testOne, opWin, ← setIntegral_eq_integral_of_forall_compl_eq_zero
    (s := box s) (fun t ht => by rw [w_off ht, zero_smul])]
  rw [← Complex.ofReal_re (∫ t in box s, _), ← integral_complex_ofReal]

  refine congrArg Complex.re (integral_congr_ae ?_)
  filter_upwards [b.center.ae] with t ht
  dsimp only
  rw [readRoot_ofReal, ← h.jade_read n b g _ ht.1 ht.2, Complex.ofReal_mul]
  rfl

variable [Kit] [RawKit] [KitSym] [TieSym]

include g in
theorem aimed_int (hd : Decodes) : IntegrableOn (aimed u n) (box s) := by
  refine h.pole_integral n (f := fun l t => target u t (path n l t)) (fun l => ?_)
  let e t := bothSolder pump (site n l t)
  have he : Continuous e := hd.regular.comp (h.site_cont n l)
  have hx := (h.path_cont n l).snd
  have ha : Continuous (fun t => tuneRow (e t) (path n l t).2) := by
    refine continuous_iff_continuousAt.mpr fun t => ?_
    exact (tuneRow_cd (hd.root _) (h.ne n l t)).continuousAt.comp (x := t) (he.prodMk hx).continuousAt
  have hc := ha.dotProduct ((Pack.enc Pack.packA).continuous_of_finiteDimensional.comp
    ((g.entry.smooth.continuous.comp (h.site_cont n l)).fst))
  refine (Complex.continuous_re.comp hc).congr (fun t => ?_)
  dsimp only [Function.comp_apply]
  rw [tuneRow_enc, Complex.ofReal_re]
  rfl

include b g in
theorem aimed_win (hd : Decodes) :
    |(∫ t in box s, w (t-s) * aimed u n t) - loupe.testOne s n i c| ≤ M ^ (0.78 : ℝ) := by
  have cw : Continuous (fun t => w (t-s)) := smooth_w.continuous.comp (continuous_id.sub continuous_const)
  have ie := h.echo_int n g
  rw [h.test_echo n b g]
  simp_rw [mul_sub]
  rw [integral_sub ((h.aimed_int n g hd).continuousOn_mul cw.continuousOn isCompact_Icc)
    (ie.continuousOn_mul cw.continuousOn isCompact_Icc), sub_sub_cancel]
  exact b.center.cancel (h.echo_cont n g) ie (h.echo_der n g) (h.echo_step n b g)

end Trail
end

/-! ### Comparison with a resolved current -/

variable [Kit] [RawKit] [KitSym] [TieSym] [CutAPI] [RawStation]
variable [BaseAPI] [MirrorOK] [StationAPI] [ReflectionAPI] [GaugeBridge]

section
variable [UIdx]

/-- The resolved current on the two launches. -/
def burst (x : StateField) (n : S2) (t : ℝ) :=
  listen x t (path n true t) + listen x t (path n false t)

def returnDigit (x : StateField) (s : ℝ) (n : S2) :=
  ∫ t in box s, w (t-s) • burst x n t

namespace Trail
variable {s : ℝ} (h : Trail s)
include h

theorem voice_cont (hd : Decodes) (x : StateField) {k : ℝ} (hk : k ∈ scales) (l) :
    Continuous (fun q : S2 × ℝ => earDyad x k q.2 (path q.1 l q.2)) :=
  continuous_ear hd x (scale_ge hk) continuous_snd (h.continuous l) (fun q => h.ne q.1 l q.2)

theorem burst_cont (hd : Decodes) (x : StateField) :
    Continuous (fun q : S2 × ℝ => burst x q.1 q.2) :=
  (continuous_finsetSum _ (fun _ hk => h.voice_cont hd x hk true)).add
    (continuous_finsetSum _ (fun _ hk => h.voice_cont hd x hk false))

variable (n : S2) {u : ESU → Phase} {x : StateField}

private theorem burst_bound (ha : Audible x u)
    (t) (ht : t ∈ box s) (ne : Real.cos t ≠ 0) :
    ‖burst x n t - 2 * aimed u n t‖ ≤
      if M^10 ≤ |Real.cos t| then 2*M^6 else 2*M ^ (-3:ℝ) := by
  let l := pole n t
  have hn := h.north n ht ne
  have hp := h.ne n l t
  have e : burst x n t = listen x t (path n l t) + listen x t (path n (!l) t) := by
    unfold burst
    cases l
    · exact add_comm _ _
    · rfl
  have he := ha.error t _ hp (h.roots n l t (Window.mem.mp ht)).2.1 hn
  rw [e, h.mate, ha.southern t _ hp hn, ← two_mul, ← mul_sub, norm_mul, Complex.norm_ofNat,
    ← h.z_pole n ht, ← mul_ite]
  exact mul_le_mul_of_nonneg_left he (by norm_num)

theorem digit_error (hd : Decodes) (b : Delay s)
    {i : Cal} {c : ℂ} {ψ : ℝ → ESU → ESU} (g : Glow s i c u ψ) (ha : Audible x u) :
    ‖returnDigit x s n - 2 * loupe.testOne s n i c‖ ≤
      8*(2*M^6) + 40*M^10*(2*M ^ (-3:ℝ)) + 2*M ^ (0.78:ℝ) := by
  refine (norm_sub_le_norm_sub_add_norm_sub _
    (2 * Complex.ofReal (∫ t in box s, w (t-s) * aimed u n t)) _).trans (add_le_add ?_ ?_)
  · have cw : Continuous (fun t => w (t-s)) := smooth_w.continuous.comp (continuous_id.sub continuous_const)
    have i1 : IntegrableOn (fun t => w (t-s) • burst x n t) (box s) :=
      (cw.smul ((h.burst_cont hd x).comp
        (continuous_const.prodMk continuous_id))).continuousOn.integrableOn_compact isCompact_Icc
    have i2 := (h.aimed_int n g hd).continuousOn_mul cw.continuousOn isCompact_Icc
    have i3 : IntegrableOn (fun t => 2 * Complex.ofReal (w (t-s) * aimed u n t)) (box s) :=
      (i2.integrable.ofReal (𝕜 := ℂ)).const_mul 2
    rw [returnDigit, ← integral_complex_ofReal, ← integral_const_mul, ← integral_sub i1 i3]
    have := M_pos
    refine b.center.bound (by positivity) (by positivity) (by positivity) (fun t ht ne => ?_)
    rw [Complex.ofReal_mul, mul_left_comm, ← Complex.real_smul, ← smul_sub, norm_smul]
    exact le_trans (mul_le_of_le_one_left (norm_nonneg _) (w_bound _)) (h.burst_bound n ha _ ht ne)
  · rw [← mul_sub, ← Complex.ofReal_sub, norm_mul, Complex.norm_ofNat, Complex.norm_real]
    exact mul_le_mul_of_nonneg_left (h.aimed_win n b g hd) (by norm_num)

theorem digit_cont (hd : Decodes) (x : StateField) : Continuous (returnDigit x s) :=
  continuous_parametric_integral_of_continuous
    ((smooth_w.continuous.comp (continuous_snd.sub continuous_const)).smul (h.burst_cont hd x))
    isCompact_Icc

end Trail

/-- The fully resolved current read at date `j`. -/
def receive (x : StateField) (j : ℕ) (ρ : Dens) : ℂ :=
  ∑ k ∈ scales, markIntegral (pulse j ρ) (testJ .actual x k)

theorem Trail.receive_eq {j : ℕ} (h : Trail (date j)) (hd : Decodes)
    (x : StateField) {ρ : Dens} (hc : Continuous ρ) :
    receive x j ρ = ∫ n, ρ n • returnDigit x (date j) n ∂area2 := by
  let s := date j
  let f k n t := w (t-s) • (earDyad x k t (path n true t) + earDyad x k t (path n false t))
  have cf k (hk : k ∈ scales) : Continuous (Function.uncurry (f k)) :=
    (smooth_w.continuous.comp (continuous_snd.sub continuous_const)).smul
      ((h.voice_cont hd x hk true).add (h.voice_cont hd x hk false))
  have ek k : markIntegral (pulse j ρ) (testJ .actual x k) =
      ∫ n, ρ n • (∫ t in box s, f k n t) ∂area2 := by
    rw [markIntegral]
    refine integral_congr_ae (Eventually.of_forall fun n => ?_)
    dsimp only
    rw [← setIntegral_eq_integral_of_forall_compl_eq_zero
      (s := box s) (fun t ht => by rw [pulse, w_off ht, zero_mul, zero_smul]), ← integral_smul]

    apply setIntegral_congr_fun measurableSet_Icc
    intro t ht
    have he l := (h.roots n l t (Window.mem.mp ht)).1
    dsimp only [f]
    rw [pulse, mul_comm, mul_smul, ← he true, ← he false]
    rfl
  simp_rw [receive, ek]
  rw [← integral_finsetSum]
  · apply integral_congr_ae
    filter_upwards with n
    rw [← Finset.smul_sum, ← integral_finsetSum]
    · simp only [f, ← Finset.smul_sum, Finset.sum_add_distrib]
      rfl
    · intro k hk
      exact ((cf k hk).comp (continuous_const.prodMk continuous_id)).continuousOn.integrableOn_compact
        isCompact_Icc
  · intro k hk
    exact (hc.smul (continuous_parametric_integral_of_continuous (cf k hk)
      isCompact_Icc)).integrable_of_hasCompactSupport (HasCompactSupport.of_compactSpace _)
end

variable [StageDuo] [TieSymOK] [CovarianceAPI] [RayCurrentAPI]
variable [FreightAPI] [KernelAPI] [GeoMetric]
variable [BandsAPI] [ExtractionBandsAPI]
variable [Calibration] [YardOK] [Pace] [PaceOK] [YardOptics]
variable [Leak.Rays.RayShape] [Geo.Match] [ShortTheory]

/-- Resolved current against a geometric test. -/
theorem receive_test {u : Hy (ESU → Phase)}
    {j : Hy ℕ} {ρ : Hy Dens} {i : HCal} {c : Hy ℂ}
    (hj : Ev (date j + 4 ≤ Yard.span))
    (hr : Ev (Continuous ρ ∧ ∀ n, ‖ρ n‖ ≤ M ^ (-0.01 : ℝ)))
    (hc : Ev (Continuous (fun n => loupe.testOne (date j) n i c)))
    (hg : Ev (∃ ψ, Glow (date j) i c u ψ))
    (ho : Ev (OnPaper u)) :
    Ev (‖receive (entryData u) j ρ -
      2 * Complex.ofReal (∫ n, ρ n * loupe.testOne (date j) n i c ∂area2)‖ ≤
      M ^ (0.72 : ℝ)) := by
  obtain ⟨ψ, hg⟩ := ev_exists.mp hg
  have he : Ev (area2.real Set.univ * (M ^ (-0.01 : ℝ) *
      (8*(2*M^6) + 40*M^10*(2*M ^ (-3:ℝ)) + 2*M ^ (0.78:ℝ))) ≤ M ^ (0.72 : ℝ)) := by price []

  have ha := audible (hg.mono fun g => g.entry) ho (entry_resolution hg)
  filter_upwards [ha, trail hj, delay hj, decodes, hr, hc, hg, he] with _ ha h b hd hr hc g he
  rw [h.receive_eq hd _ hr.1, ← integral_complex_ofReal, ← integral_const_mul, ← integral_sub]
  · rw [mul_comm] at he
    refine le_trans (norm_integral_le_of_norm_le_const (Eventually.of_forall fun n => ?_)) he
    rw [Complex.ofReal_mul, mul_left_comm, ← Complex.real_smul, ← smul_sub, norm_smul]
    exact mul_le_mul (hr.2 n) (h.digit_error n hd b g ha) (norm_nonneg _) (Real.rpow_nonneg M_pos.le _)
  · exact (hr.1.smul (h.digit_cont hd _)).integrable_of_hasCompactSupport
      (HasCompactSupport.of_compactSpace _)
  · exact ((Complex.continuous_ofReal.comp (hr.1.mul hc)).const_mul _).integrable_of_hasCompactSupport
      (HasCompactSupport.of_compactSpace _)

end

/-!
## The kick on Jacobi columns

The perturbed ray-force pairing is local, so the patched approximation to the Jacobi
column suffices on a galaxy. We apply the resolved current calculation to that
approximation. This identifies the kick (up to acceptable error) with the angular
readout used for calibration. See Ysoft.
-/

section
open scoped RM.Wprice

open Wave.WStable
open scoped FastInstances.Euclidean
open scoped Bay Years.TimePrice ComplexConjugate

theorem discrepancy {J T R : ℂ} {a b t e d : ℝ} (ht : 0 ≤ t)
    (hp : (a:ℂ) = (-t:ℝ) * (J+T)) (hj : ‖J - R‖ ≤ e) (hk : ‖T‖ ≤ e)
    (hr : ‖R - 2*b‖ ≤ d) :
    |a + 2*t*b| ≤ t * (e + e + d) := by
  rw [← Real.norm_eq_abs, ← Complex.norm_real, Complex.ofReal_add, hp]
  push_cast
  have he : -(t:ℂ) * (J+T) + 2*t*b = -(t:ℂ) * ((J-R + T) + (R - 2*b)) := by ring
  rw [he, norm_mul, norm_neg, Complex.norm_real, Real.norm_of_nonneg ht]
  exact mul_le_mul_of_nonneg_left ((norm_add_le ..).trans
    (add_le_add ((norm_add_le ..).trans (add_le_add hj hk)) hr)) ht

variable [Request] [Design] [Scene]
variable [Sparse]

/-! ### Day and density estimates -/

theorem spray_cost {ρ : Hy Dens} (hr : Spray ρ) :
    Ev (Continuous ρ ∧ ∀ n, ‖ρ n‖ ≤ M ^ (-0.01 : ℝ)) := by
  have : Ev (∀ n, ContinuousAt ρ n ∧ ‖ρ n‖ ≤ M ^ (-0.01 : ℝ)) := by
    refine ev_forall.mpr fun n => ?_
    have hj := hr.jets n 0
    have he : Ev (‖(ρ ∘ sph.toSph) n.val‖ ≤ M ^ (-0.01 : ℝ)) := by
      price [hj.val]
    filter_upwards [he, hj.cd] with _ he hc
    have iden : (ρ ∘ sph.toSph) ∘ Subtype.val = ρ :=
      funext fun _ => congrArg _ (sph.toSph_incl _)
    rw [← iden]
    exact ⟨hc.continuousAt.comp continuous_subtype_val.continuousAt, he⟩
  exact this.mono fun h => ⟨continuous_iff_continuousAt.mpr fun n => (h n).1, fun n => (h n).2⟩

section
variable [Pace] [Timing]

theorem day_bounds {j : Hy ℕ} (hj : Ev (j ∈ days)) :
    Ev (50 ≤ date j ∧ |date j| ≤ M ^ (-1.0012 : ℝ)) := by
  have h : Ev ((10:ℝ) ≤ j ∧ (j : ℝ) ≤ pulseDay) :=
    hj.mono fun h => by
      obtain ⟨a, b⟩ := Finset.mem_Ico.mp h
      exact_mod_cast And.intro a b.le
  unfold date
  price [h, pulseDay_span, rates_sigma, Real.pi_gt_three, Real.pi_le_four]

end

/-! ### Real measurements -/

section
variable [UIdx]

def sensor (i : Cal) (c : ℂ) : Tune →L[ℝ] ℝ :=
  Complex.reCLM ∘L
  ((c • (Complex.conjCLE : ℂ →L[ℝ] ℂ))) ∘L (PiLp.proj 2 _ i)

theorem sensor_apply (i : Cal) (c : ℂ) (x : Tune) : sensor i c x = (c * conj (x i)).re := rfl

theorem valve_apply (x : Tune) (i : Cal) :
    valve x i = if i.vol ≤ ear then x i else 0 := by
  rw [valve, Tune.cut_apply, ear]
  norm_num

variable [Pace] [Lumen] [Yard]
variable {ρ : Dens} {j : ℕ} (h : loupe.ClearSound (date j)) {i : Cal} (c : ℂ)
include h

theorem reading (hi : i.vol ≤ ear) (n) :
    sensor i c (loupe.read (date j) n) = loupe.testOne (date j) n i c := by
  rw [sensor_apply, h.test _ _ hi, mul_comm]

theorem test_cont (hi : i.vol ≤ ear) :
    Continuous (fun n => loupe.testOne (date j) n i c) := by
  simp_rw [← reading h c hi]
  exact (sensor i c).continuous.comp h.continuous

theorem sensor_sound (hc : Continuous ρ) :
    sensor i c (sound ρ j) =
      ∫ n, ρ n * sensor i c (loupe.read (date j) n) ∂area2 := by
  rw [sound, ← ContinuousLinearMap.integral_comp_comm]
  · simp_rw [map_smul, smul_eq_mul]
  · exact (hc.smul h.continuous).integrable_of_hasCompactSupport
      (HasCompactSupport.of_compactSpace _)

end

theorem sensor_bound {x : HTune}
    (h : ∀ (i : HCal) {c : Hy ℂ}, Ev (‖(c : ℂ)‖ ≤ 1) →
      Ev (|sensor i c x| ≤ m * M ^ (0.71 : ℝ))) :
    Ev (‖x‖ ≤ m * M ^ (0.66 : ℝ)) := by
  have hcard : Ev ((Fintype.card Cal : ℝ) ≤ 2 * (mid + 5)^3) := by
    apply Ev.of_forall
    intro
    refine le_trans (Nat.cast_le.mpr Cal.card_le) ?_
    push_cast
    gcongr
    exact Nat.floor_le mid_pos.le
  have ep : Ev (Fintype.card Cal * (2*(m * M ^ (0.71 : ℝ))) ≤ m * M ^ (0.66 : ℝ)) := by
    price [hcard]
  have hx : Ev (∀ i, ‖x i‖ ≤ 2*(m * M ^ (0.71 : ℝ))) := by
    have : ∀ [UIdx], Nonempty Cal := cal_nonempty
    refine ev_forall'.mpr fun i => ?_
    filter_upwards [h i (c := 1) (.of_forall (by simp)), h i (c := Complex.I) (.of_forall (by simp))]
      with _ a b
    rw [two_mul]
    refine (Complex.norm_le_abs_re_add_abs_im _).trans ?_
    simpa [sensor_apply, Complex.mul_re] using add_le_add a b
  filter_upwards [hx, ep] with _ hx ep
  classical
  have he : (x : Tune) = ∑ i, PiLp.single 2 i (x i) := by
    ext i
    simp
  rw [he]
  refine (norm_sum_le ..).trans ?_
  simp_rw [PiLp.norm_single]
  exact (Finset.sum_le_sum fun i _ => hx i).trans (by simpa)

/-! ### Local test -/

section
variable [PaneAPI] [GalaxyAPI] [BaseAPI]
variable {I : Type} [Swap I] [Fintype I]

theorem bra_norm {x y : Hy (CField I)} (hx : Ev (Fits 1 x)) (hy : Ev (Fits 1 y)) :
    Ev (‖cbra x y‖ ≤ wnorm 1 x * wnorm 1 y) :=
  (hx.and hy).mono fun h => h.1.self.cbra_le_one h.2.self

theorem local_test {x y : Hy (CField I)} {i : HPane}
    (hf : Ev (FinSupp x))
    (hx : OBall puff 1 x 1) (hn : RM.Near x i)
    (hy : OBall coarse 1 y 1)
    (ha : ∀ j : HPane, Galaxy j i → OBall puff 1 (tile j y) (M ^ (0.9 : ℝ))) :
    Ev (‖cbra x y‖ ≤ M ^ (0.89 : ℝ)) := by
  have est : Ev (∀ j, ‖cbra x (tile j y)‖ ≤
      M ^ (0.895 : ℝ) * ((1 + arc (mark i) (mark j)) ^ 2)⁻¹) := by
    apply ev_forall'.mpr
    intro j
    have ja : Ev (0 ≤ arc (mark i) (mark j) ∧ arc (mark i) (mark j) ≤ Period.len / 2) :=
      .of_forall ⟨arc_nonneg .., arc_bound ..⟩
    by_cases hg : Galaxy i j
    · have h := ha j hg.symm
      unfold Galaxy at hg
      price [bra_norm hx.fits h.fits, hx.norm, h.norm, hg, ja]
    · have h : Moot (tile j x) := by
        simpa only [sub_zero] using (hn.away hg).moot_tile (by simpa only [sub_zero] using hx.fits)
      have e : Ev (‖cbra x (tile j y)‖ = ‖cbra (tile j x) y‖) :=
        hf.mono fun f => by
          rw [f.cbraLaw', (tile_shutter j).dag, shutter_cbarMat (tile_shutter j)]
      price [e, bra_norm h.fits hy.fits, h.norm, hy.norm, ja, length_bounds]

  obtain ⟨C, hC⟩ := sum_mark_decay
  have hp : Ev (M ^ (0.895 : ℝ) * C ≤ M ^ (0.89 : ℝ)) := by price []
  filter_upwards [est, hp] with _ est hp
  have he : cbra x y = ∑ j, cbra x (tile j y) := by
    rw [← cbra_sum_right, ← MatOp.sum_ap, sum_tile, MatOp.one_ap]
  rw [he]
  refine (norm_sum_le_of_le _ fun j _ => est j).trans (le_trans ?_ hp)
  rw [← Finset.mul_sum]
  exact mul_le_mul_of_nonneg_left (hC _) (Real.rpow_nonneg M_pos.le _)

end

/-! ### Testing a packet -/

variable [BaseAPI]
variable [Kit] [KitCost] [RoughAPI] [KitBasic] [Angel]

theorem u_cost : OMB .base (full 8) 1 injectU 1 := by
  simpa only [Lane.wt_zero] using! KitCost.u.shift.omb (s := 8) (t := 0) (by norm_num)

theorem k_cost : OMB .base 1 1 opK 1 := KitCost.k.shift.l2

theorem probe_real [UIdx] (i : Cal) (c : ℂ) : cbar (realAngel i c) = realAngel i c := by
  simp only [realAngel]
  rw [map_smulₛₗ, map_add, cbar_cbar, add_comm]
  rw [map_inv₀, map_ofNat]

variable [Pace] [Dial] [Rack] [AngelOK]

theorem probe_cost (i : HCal) {c : Hy ℂ} (hc : Ev (‖(c : ℂ)‖ ≤ 1)) :
    OBall coarse (full 8) (realAngel i c) 1 := by
  have : OBall coarse (full 8) ((2 : ℂ)⁻¹ • (c • angel i + conj c • angel i.flip)) 1 := by
    wprice [hc, AngelOK.price i, AngelOK.price i.flip]
  refine this.congr (AngelOK.real.mono fun h => ?_)
  rw [realAngel, map_smulₛₗ, h]

theorem packet_pair {p : Hy Raw} (hf : Ev p.Finite)
    (i : HCal) {c : Hy ℂ} (hc : Ev (‖(c : ℂ)‖ ≤ 1)) :
    Ev (cbra p.actual (realAngel i c) =
      cbra p.J (injectU (realAngel i c)) + cbra p.T (opK (injectU (realAngel i c)))) := by
  filter_upwards [u_cost.maps, k_cost.maps, (probe_cost i hc).fits, hf,
    KitBasic.k_dag, KitBasic.k_bar, KitBasic.u_bar] with _ hu hk hy hf d b v
  have hw : Fits 1 (p.J + opK p.T) := (hf.1.fits _).add (hk.ap (hf.2.fits _))
  rw [Raw.actual, hu.dag.cbraLaw (by rwa [inv_one]) (by rwa [inv_inv, probe_real]),
    MatOp.dag_dag, v, cbra_add_left, hf.2.cbraLaw, d, b]

theorem prize_probe {f : Hy Wave} (h : Score 0.1 f) (i : HCal) (c : Hy ℂ) :
    Ev (cbra f (realAngel i c) = Complex.ofReal (c * conj (prize f i)).re) := by
  filter_upwards [h.bound.fits, h.musical, (AngelOK.price i).fits] with _ hf g hi
  have b := (full (I := WaveIx)).one_le (by norm_num : (0:ℝ) ≤ 8)
  have hz := (hf.wmono b).cbra_cbar_cbar ((hi.wmono b).smul c)
  rw [g.real] at hz
  have hp : cbra f (angel i) = conj (prize f i) := by
    rw [cbra, g.real, ← conj_pair]
    rfl
  rw [realAngel, cbra_smul_right, cbra_add_right, hz, cbra_smul_right, hp, Complex.add_conj,
    Complex.ofReal_mul, Complex.ofReal_ofNat]
  ring

/-! ### The measured kick -/

variable [Timing] [PaneAPI] [GalaxyAPI]
variable [Yard] [Stage] [Lumen] [Paint] [ReadOK] [Lantern]
variable [RawKit] [Primitive] [KitSym] [TieSym] [StageOK] [EulerAPI]
variable [CutAPI] [RawStation] [MirrorOK] [StationAPI] [ReflectionAPI] [GaugeBridge]
variable [StageDuo] [TieSymOK] [CovarianceAPI] [RayCurrentAPI]
variable [FreightAPI] [KernelAPI] [GeoMetric] [BandsAPI] [ExtractionBandsAPI]
variable [Calibration] [YardOK] [PaceOK] [YardOptics] [Leak.Rays.RayShape]
variable [Geo.Match] [Ray.ShortTheory] [Ray.FlowTheory] [Ray.GaugeTheory]
variable [KitCook]

theorem kick_sensor {j : Hy ℕ} {ρ : Hy Dens} {f : Hy Wave}
    (hj : Ev (j ∈ days)) (hr : Spray ρ)
    (ha : Actual (paneAt (date j)) (pulse j ρ) f) (hs : Score 0.1 f)
    (i : HCal) {c : Hy ℂ} (hc : Ev (‖(c : ℂ)‖ ≤ 1)) :
    Ev (|sensor i c (valve (prize f) + (2*m) • sound ρ j)| ≤ m * M ^ (0.71 : ℝ)) := by
  have hclear : Ev (loupe.ClearSound (date j)) := by
    filter_upwards [hj, listening_span, ReadOK.observes] with _ hj hl h
    exact h.windows _ ((Nat.cast_le.mpr (Finset.mem_Ico.mp hj).2.le).trans hl.2)
  have hd := spray_cost hr
  by_cases hi : Ev (i.vol ≤ ear)
  swap
  · filter_upwards [ev_not.mpr hi, hclear, hd] with _ hi h hd
    rw [map_add, map_smul, sensor_sound h c hd.1]
    have hz n : loupe.read (date j) n i = 0 := ite_eq_right hi
    simp [sensor_apply, valve_apply, hi, hz]
    exact mul_nonneg m_pos.le (Real.rpow_nonneg M_pos.le _)

  -- Lantern approximates the probe by an actual perturbation.
  have hdate := day_bounds hj
  have span : Ev (date j + 4 ≤ Yard.span) := by unfold Yard.span; price [hdate]
  have hi' : Ev (i.vol ≤ mid / 2) := by unfold ear at hi; price [hi]
  obtain ⟨u, hg, hu, huj, hut⟩ := Lantern.glow (s := date j) (by price [hdate]) hi' hc

  -- Locality reduces both slots; only the current slot remains.
  obtain ⟨p, nj, nt, cj, ct, hp⟩ := ha
  have cu : OBall coarse 1 (injectU (realAngel i c)) 1 := by wprice [probe_cost i hc, u_cost]
  have ej := local_test (hp.mono fun g => g.1.1) cj nj (by wprice [cu, hu]) huj
  have et := local_test (hp.mono fun g => g.1.2) ct nt (by wprice [cu, k_cost]) hut

  -- Resolve and compare to the angular readout.
  have on : Ev (OnPaper u) := by
    filter_upwards [hg, StageOK.background, KitCook.k_eq] with _ hg hb hk
    obtain ⟨_, hg⟩ := hg
    exact EulerAPI.onPaper ⟨hb, hk⟩ hg.entry
  have er := receive_test span hd ((hclear.and hi).mono fun g => test_cont g.1 _ g.2) hg on
  have ep : Ev (m * (M^(0.89 : ℝ)+M^(0.89 : ℝ)+M^(0.72 : ℝ)) ≤ m * M^(0.71 : ℝ)) := by price []
  filter_upwards [ej, et, er, hp, prize_probe hs i c, packet_pair (hp.mono fun g => g.1) i hc,
    hd, hclear, hi, on, ep] with _ ej et er hp hz hw hd h hi ho ep
  rw [map_add, map_smul, smul_eq_mul, sensor_apply, valve_apply, ite_eq_left hi, sensor_sound h c hd.1]
  simp_rw [reading h c hi]
  rw [cbra_sub_right, hp.2.2 _ ho.data_fits] at ej
  exact (discrepancy m_pos.le (by rw [← hz, hp.2.1, cbra_rsmul_left, hw]) ej et er).trans ep

variable [Mosaic] [Vac] [Rain] [RainOK] [Silver]

theorem sprung [Span] [GoodSpan] {j : Hy ℕ} {ρ : Hy Dens}
    (ht : Ev (tT = fullT)) (hj : RainDay j ρ) :
    Ev (‖valve (prize (rain j ρ)) + (2 * m) • sound ρ j‖ ≤ m * M ^ (0.66 : ℝ)) := by
  obtain ⟨_, h⟩ := Silver.packets ht
  exact sensor_bound (kick_sensor hj.mem hj.spray (h hj).1 (RainOK.day hj).score)

end

end
end

end OAI.MathematicalPhysics.VacuumCollapse.SmoothBranching.ADS.Soft.Packet
