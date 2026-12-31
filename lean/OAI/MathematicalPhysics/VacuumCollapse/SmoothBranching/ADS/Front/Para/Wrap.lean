module

public import OAI.MathematicalPhysics.VacuumCollapse.SmoothBranching.ADS.Years.PastRootPrice
public import OAI.MathematicalPhysics.VacuumCollapse.SmoothBranching.ADS.Front.APIParaCups
public import OAI.MathematicalPhysics.VacuumCollapse.SmoothBranching.ADS.Front.Para.Circuit
public import OAI.MathematicalPhysics.VacuumCollapse.SmoothBranching.ADS.Front.APIParaFlame
public import OAI.MathematicalPhysics.VacuumCollapse.SmoothBranching.ADS.RM.BaseTimeAPI
import OAI.MathematicalPhysics.VacuumCollapse.SmoothBranching.RealArith

/-!
# Periodizing an early response

Elementary analysis to go between the spatial evolutions and
cylindrical estimates in our parametrix argument, for the early
wave of ADS.

* First, tools at classical indices, e.g. `Wrap.periodize`:
  starting with an evolution on `hours`, multiplying by the taper
  and periodizing gives a cylindrical wave; the equation picks up
  a single new error, also a periodization.
* Next, some bookkeeping: timing, spectral zones (e.g. `bandRoom`),
  relative allowances and paths over the early interval.
-/

namespace OAI.MathematicalPhysics.VacuumCollapse.SmoothBranching.ADS.Front.Para

set_option autoImplicit false

@[expose] public section
noncomputable section
open scoped RealArith

section

open Micro RM Years Lamp Set Filter MeasureTheory
open scoped ContDiff Topology

variable [Request] [Design] [Moment] [Tempo]

/-! ## Taper properties -/

structure Wrap : Prop where
  late : 1 ≤ noon
  room : 2 * noon < Yperiod / 4
  mild (t : ℝ) : |deriv taper t| ≤ 1

theorem taper_smooth : ContDiff ℝ ∞ taper :=
  contDiff_const.sub (Ramp.step_smooth.comp ((contDiff_id.div_const _).sub contDiff_const))

theorem taper_deriv (t : ℝ) :
    deriv taper t = -(Ramp.root (t / noon - 1)^2 * (1 / noon)) :=
  (((Ramp.step_deriv _).comp t (((hasDerivAt_id' t).div_const _).sub_const 1)).const_sub 1).deriv

theorem taper_le (t : ℝ) : |taper t| ≤ 1 := by
  rw [taper, abs_of_nonneg (sub_nonneg.mpr (Ramp.step_le_one _))]
  exact sub_le_self _ (Ramp.step_nonneg _)

omit [Request] [Design] [Moment] [Tempo] in
theorem exists_root_bound : ∃ B : ℝ, ∀ x, Ramp.root x ^ 2 ≤ B := by
  refine ⟨1 / Ramp.mass, fun x => ?_⟩
  rw [Ramp.root, div_pow, Real.sq_sqrt Ramp.mass_pos.le]
  have h₀ : 0 ≤ Ramp.bump x := mul_nonneg (Real.smoothTransition.nonneg _)
    (Real.smoothTransition.nonneg _)
  have h₁ : Ramp.bump x ≤ 1 := le_trans
    (mul_le_of_le_one_right (Real.smoothTransition.nonneg _) (Real.smoothTransition.le_one _))
    (Real.smoothTransition.le_one _)
  exact div_le_div_of_nonneg_right (pow_le_one₀ h₀ h₁) Ramp.mass_pos.le

theorem wrap_of_bounds {B : ℝ} (h : ∀ x, Ramp.root x ^ 2 ≤ B)
    (hl : 1 ≤ noon) (hb : B ≤ noon) (hr : 2 * noon < Yperiod / 4) :
    Wrap := by
  have hp := zero_lt_one.trans_le hl
  refine ⟨hl, hr, fun t => ?_⟩
  rw [taper_deriv, abs_neg, ← mul_div_assoc, mul_one,
    abs_of_nonneg (div_nonneg (sq_nonneg _) hp.le), div_le_one hp]
  exact (h _).trans hb

namespace Wrap

variable (h : Wrap) {t : ℝ}
include h

theorem window : Window hours := by
  refine ⟨fun ht => Icc_subset_Icc_right ht.2, fun ht => ht.1,
    isCompact_Icc, Icc_subset_Icc_right ?_⟩
  rarith [h.late]

theorem pos : 0 < noon := zero_lt_one.trans_le h.late

theorem early (ht : t ≤ noon) : taper t = 1 ∧ deriv taper t = 0 := by
  have hs : t / noon - 1 ≤ 0 := sub_nonpos.mpr ((div_le_one h.pos).mpr ht)
  rw [taper_deriv, Ramp.root_zero (.inl hs), taper, Ramp.step_zero hs]
  simp

theorem endgame (ht : 2 * noon ≤ t) : taper t = 0 ∧ deriv taper t = 0 := by
  have hs : 1 ≤ t / noon - 1 := by rarith [(le_div_iff₀ h.pos).mpr ht]
  rw [taper_deriv, Ramp.root_zero (.inr hs), taper, Ramp.step_one hs]
  simp

end Wrap

/-! ## Tapering -/

abbrev Signal := ℝ → SField WaveIx

def clip (t : ℝ) : ℝ := max 0 (min t (2 * noon))

theorem clip_eq {t : ℝ} (ht : t ∈ hours) : clip t = t := by
  rw [clip, min_eq_left ht.2, max_eq_right ht.1]

theorem clip_cont : Continuous clip :=
  continuous_const.max (continuous_id.min continuous_const)

theorem Wrap.clip_mem (h : Wrap) (t : ℝ) : clip t ∈ hours :=
  ⟨le_max_left .., max_le (mul_nonneg (by norm_num) h.pos.le) (min_le_right ..)⟩

/-- Taper a path, extending it by zero on the right. This uses its
initial value on the negative half-line (our inputs will start at zero). -/
def fade (x : Signal) : Signal := fun t => taper t • x (clip t)

/-- Action of the derivative specifically falling on the taper. -/
def tip (x : Signal) : Signal := fun t => deriv taper t • x (clip t)

structure Early (x : Signal) : Prop where
  narrow : Narrow univ x
  vanishes {t} : t ∉ hours → x t = 0

variable {x y : Signal}

theorem Early.add (hx : Early x) (hy : Early y) : Early (x + y) :=
  ⟨hx.narrow.add hy.narrow, fun ht => by rw [Pi.add_apply, hx.vanishes ht, hy.vanishes ht, add_zero]⟩

theorem fade_eq (x : Signal) {t} (ht : t ∈ hours) : fade x t = taper t • x t := by
  rw [fade, clip_eq ht]

theorem tip_eq (x : Signal) {t} (ht : t ∈ hours) : tip x t = deriv taper t • x t := by
  rw [tip, clip_eq ht]

namespace Wrap

variable (h : Wrap)
include h

omit h in
theorem front {t} (ht : t ≤ 0) (hx : x 0 = 0) :
    fade x t = 0 ∧ tip x t = 0 := by
  have hc : clip t = 0 := max_eq_left ((min_le_left ..).trans ht)
  rw [fade, tip, hc, hx, smul_zero, smul_zero]; exact ⟨rfl, rfl⟩

theorem back {t} (ht : 2 * noon ≤ t) (x : Signal) :
    fade x t = 0 ∧ tip x t = 0 := by
  obtain ⟨hu, hv⟩ := h.endgame ht
  rw [fade, tip, hu, hv, zero_smul]; exact ⟨rfl, rfl⟩

theorem fade_vanishes (hx : x 0 = 0) {t} (ht : t ∉ hours) : fade x t = 0 := by
  rcases le_total t 0 with hl|hl
  · exact (front hl hx).1
  · exact (h.back (le_of_not_gt fun hr => ht ⟨hl, hr.le⟩) x).1

theorem tip_mem (x : Signal) {t} (ht : tip x t ≠ 0) : t ∈ Icc noon (2 * noon) := by
  constructor <;> apply le_of_not_gt <;> intro ha
  · exact ht (by rw [tip, (h.early ha.le).2, zero_smul])
  · exact ht (h.back ha.le x).2

theorem early_fade (hx : Narrow hours x) (hz : x 0 = 0) : Early (fade x) :=
  ⟨(hx.comp clip_cont.continuousOn (fun _ _ => h.clip_mem _)).rsmul
    taper_smooth.continuous.continuousOn, fun ht => h.fade_vanishes hz ht⟩

theorem early_tip (hx : Narrow hours x) : Early (tip x) := by
  refine ⟨(hx.comp clip_cont.continuousOn (fun _ _ => h.clip_mem _)).rsmul
    (taper_smooth.continuous_deriv (by simp)).continuousOn, fun ht => ?_⟩
  by_contra hn
  obtain ⟨hl, hr⟩ := h.tip_mem x hn
  exact ht ⟨h.pos.le.trans hl, hr⟩

omit [Request] [Design] [Moment] [Tempo] h in
private theorem patch {f : ℝ → ℂ} {z : ℂ} {t : ℝ} {A B : Set ℝ}
    (hA : IsClosed A) (hB : IsClosed B) (hr : ∀ s, s ∈ A ∨ s ∈ B)
    (ha : t ∈ A → HasDerivWithinAt f z A t) (hb : t ∈ B → HasDerivWithinAt f z B t) :
    HasDerivAt f z t := by
  by_cases a : t ∈ A
  · by_cases b : t ∈ B
    · exact ((ha a).union (hb b)).hasDerivAt (Filter.Eventually.of_forall hr)
    · exact (ha a).hasDerivAt (mem_of_superset (hB.isOpen_compl.mem_nhds b)
        (fun s hs => (hr s).resolve_right hs))
  · exact (hb ((hr t).resolve_left a)).hasDerivAt (mem_of_superset
      (hA.isOpen_compl.mem_nhds a) (fun s hs => (hr s).resolve_left hs))

theorem fade_deriv (hx : x 0 = 0) (hy : y 0 = 0) (hd : PathDerivOn hours x y) (i t) :
    HasDerivAt (fun s => fade x s i) ((fade y + tip x) t i) t := by
  let B := (Ioo 0 (2 * noon))ᶜ
  have hz {z : Signal} (hz : z 0 = 0) {s} (hs : s ∈ B) :
      fade z s = 0 ∧ tip z s = 0 := by
    rcases le_or_gt s 0 with hl|hl
    · exact front hl hz
    exact h.back (le_of_not_gt fun hr => hs ⟨hl, hr⟩) z
  rw [Pi.add_apply]
  refine patch (A:=hours) (B:=B) isClosed_Icc isOpen_Ioo.isClosed_compl
    (fun s => or_iff_not_imp_left.mpr fun hn h' => hn (Ioo_subset_Icc_self h')) ?_ ?_
  · intro ht
    rw [fade_eq y ht, tip_eq x ht]
    have ht' := (taper_smooth.differentiable (by simp) t).hasDerivAt
    exact (ht'.hasDerivWithinAt.smul (hd i t ht)).congr_of_mem
      (fun _ hs => congrFun (fade_eq x hs) i) ht
  · intro ht
    rw [(hz hy ht).1, (hz hx ht).2, add_zero]
    exact (hasDerivWithinAt_const t B 0).congr_of_mem
      (fun _ hs => congrFun (hz hx hs).1 i) ht

end Wrap

/-! ## Refolding -/

omit [Tempo] in
theorem shift_fold (t : ℝ) : ∃ k : ℤ, foldTime t = t - k • Yperiod :=
  ⟨_, eq_sub_of_add_eq (toIcoMod_add_toIcoDiv_zsmul ..)⟩

namespace Wrap

variable (h : Wrap)
include h

theorem fold_mid (hx : Early x) (t : ℝ) (ht : |t| < 3 * Yperiod / 4) :
    x (foldTime t) = x t := by
  have hz (f : SField WaveIx → ℝ) (hf : f 0 = 0) :
      f (x (foldTime t)) = f (x t) := by
    refine fold_support (fun t => f (x t)) (fun s hs => ?_) t ht
    have : s ∉ hours := by
      intro hn
      rcases hs with l | r
      · rarith [l, hn.1, Yperiod_pos]
      · exact (not_lt_of_ge r) (hn.2.trans_lt h.room)
    rw [hx.vanishes this, hf]
  exact funext fun i => Complex.ext (hz (fun v => (v i).re) rfl) (hz (fun v => (v i).im) rfl)

theorem fold_loc (t : ℝ) :
    ∃ r, foldTime t = t - r ∧
      ∀ᶠ s in 𝓝 t, ∀ x, Early x → x (foldTime s) = x (s - r) := by
  obtain ⟨k, hk⟩ := shift_fold t
  have hm : |t - k • Yperiod| < 3 * Yperiod / 4 := by
    rw [← hk]
    exact (foldTime_bound t).trans_lt (by rarith [Yperiod_pos])
  refine ⟨_, hk, ?_⟩
  filter_upwards [((continuous_id'.sub continuous_const).abs).continuousAt.eventually
    (gt_mem_nhds hm)] with s hs x hx
  rw [← h.fold_mid hx (s - k • Yperiod) hs, foldTime_periodic.sub_zsmul_eq]

theorem fold_cont (hx : Early x) : Continuous (fun t => x (foldTime t)) := by
  rw [continuous_iff_continuousAt]
  intro t
  obtain ⟨r, -, hr⟩ := h.fold_loc t
  have hc : Continuous (fun s => x (s-r)) :=
    (continuousOn_univ.mp hx.narrow.continuousOn).comp (continuous_id'.sub continuous_const)
  exact hc.continuousAt.congr (hr.mono fun _ e => (e x hx).symm)

theorem fold_deriv (hx : Early x)
    (hd : ∀ i t, HasDerivAt (fun s => x s i) (y t i) t) (t i) :
    HasDerivAt (fun s => x (foldTime s) i) (y (foldTime t) i) t := by
  obtain ⟨r, he, hr⟩ := h.fold_loc t
  rw [he]
  exact ((hd i _).comp_sub_const t r).congr_of_eventuallyEq
    (hr.mono fun _ e => congrFun (e x hx) i)

variable [TimeAPI]

theorem fold_tl (hx : Early x) (w) : TL2 w (fun s => x (foldTime s)) := by
  refine .of_finite (.cont (h.fold_cont hx)) ?_
  obtain ⟨s, hs, e⟩ := hx.narrow.support
  refine hs.subset ?_
  rintro i ⟨t, ht⟩
  by_contra hi
  exact ht (e _ trivial _ hi)

theorem loop_at (hx : Early x) : atTime (loop x) = fun t => x (foldTime t) :=
  atTime_byTime (foldTime_periodic.comp x) (h.fold_cont hx)

theorem loop_fits (hx : Early x) : Fits 1 (loop x) :=
  fits_byTime (h.fold_tl hx 1)

theorem loop_deriv (hx : Early x) (hy : Early y)
    (hd : ∀ i t, HasDerivAt (fun s => x s i) (y t i) t) :
    frameOp 0 (loop x) = loop y ∧ Fits (full 1) (loop x) :=
  ⟨deriv_byTime (foldTime_periodic.comp x) (.cont (h.fold_cont hy)) (h.fold_deriv hx hd),
    fits_full_byTime (foldTime_periodic.comp x) (h.fold_tl hx _) (h.fold_tl hy _) (h.fold_deriv hx hd)⟩

theorem loop_act (hx : Early x) {A : COp WaveIx WaveIx} {S}
    (hA : LocalTime A S) :
    A (loop x) = loop (fun t => S t (x t)) := by
  rw [loop, loop, hA.ap_byTime (.cont (h.fold_cont hx))]
  refine congrArg _ (funext fun t => ?_)
  obtain ⟨k, hk⟩ := shift_fold t
  rw [hk, show Yperiod = Period.len from rfl, hA.periodic.sub_zsmul_eq]

end Wrap

/-! ## Returning to the early cell and norms -/

theorem Wrap.fold_ae (h : Wrap) (hx : Early x) : (fun t => x (foldTime t)) =ᵐ[timeVol] x := by
  rw [timeVol, Measure.restrict_congr_set (Ioc_ae_eq_Icc.trans Ico_ae_eq_Icc.symm),
    show Period.len = Yperiod from rfl]
  filter_upwards [ae_restrict_mem measurableSet_Ico] with t ht
  have hp := Yperiod_pos
  rcases le_total t (Yperiod/2) with hl|hr
  · exact h.fold_mid hx t (by rw [abs_of_nonneg ht.1]; rarith [hl, hp])
  · have hn : t ∉ hours := fun ht => by rarith [ht.2, hr, hp, h.room]
    have hm : t - Yperiod ∉ hours := fun hs => by rarith [ht.2, hs.1]
    have hs : |t - Yperiod| < 3 * Yperiod / 4 := abs_lt.mpr
      ⟨by rarith [hr, hp], by rarith [ht.2, hp]⟩
    rw [← foldTime_periodic.sub_eq t, h.fold_mid hx _ hs, hx.vanishes hn, hx.vanishes hm]

theorem Early.timeSize (hx : Early x) : Lamp.timeSize x = bulk hours x := by
  rw [Lamp.timeSize, bulk, setIntegral_eq_integral_of_forall_compl_eq_zero
    (fun _ ht => by rw [hx.vanishes ht, wnorm_zero, sq, zero_mul])]

namespace Wrap

variable (h : Wrap) [TimeAPI]
include h

theorem loop_eq (hx : Early x) : loop x = byTime x :=
  byTime_congr (h.fold_ae hx)

private theorem integral_fold (hx : Early x) (F : SField WaveIx → ℝ) (hz : F 0 = 0) :
    (∫ t, F (atTime (loop x) t) ∂timeVol) = ∫ t in hours, F (x t) := by
  have hs : hours ⊆ Icc 0 Period.len := Icc_subset_Icc_right
    (show _ ≤ Yperiod by rarith [h.room, Yperiod_pos])
  have hall {A} (hA : hours ⊆ A) : (∫ t in A, F (x t)) = ∫ t, F (x t) :=
    setIntegral_eq_integral_of_forall_compl_eq_zero fun t ht => by
      rw [hx.vanishes (mt (@hA t) ht), hz]
  have e : (fun t => F (x (foldTime t))) =ᵐ[timeVol] fun t => F (x t) := (h.fold_ae hx).fun_comp F
  rw [h.loop_at hx, integral_congr_ae e, timeVol,
    Measure.restrict_congr_set Ioc_ae_eq_Icc, hall hs, hall Subset.rfl]

theorem loop_mass (hx : Early x) :
    (∫ t, wnorm 1 (atTime (loop x) t) ∂timeVol) = mass hours x :=
  h.integral_fold hx _ (wnorm_zero _)

theorem loop_bulk (hx : Early x) : wnorm 1 (loop x) = bulk hours x := by
  rw [← Real.sqrt_sq (wnorm_nonneg ..), wnorm_sq_eq_atTime_one (h.loop_fits hx)]
  exact congrArg Real.sqrt (h.integral_fold hx (fun v => wnorm 1 v ^ 2) (by rw [wnorm_zero, sq, zero_mul]))

theorem loop_cont {E : Type} [TopologicalSpace E] {x : E → Signal}
    (hc : Continuous (Function.uncurry x)) (hx : ∀ u, Early (x u)) :
    Continuous (fun u => loop (x u)) := by
  refine continuous_pi fun i => ?_
  rcases i with ⟨⟨k, l⟩, i⟩
  let f (u : E) (t : ℝ) := star (tmode k t) * x u t (l, i)
  have hf : Continuous (Function.uncurry f) :=
    (((contDiff_tmode _).continuous.comp continuous_snd).star).mul
      (continuous_pi_iff.mp hc _)
  have hI : Continuous (fun u => ∫ t in (0:ℝ)..Period.len, f u t) :=
    intervalIntegral.continuous_parametric_intervalIntegral_of_continuous hf continuous_const
  refine hI.congr fun u => ?_
  change _ = fiber k (loop (x u)) (l, i)
  have hi : Integrable (fun t => x u t (l, i)) timeVol :=
    memLp_one_iff_integrable.mp (memLp_timeVol
      (continuousOn_univ.mp ((hx u).narrow.component _)))
  have hl : 0 ≤ Period.len := Yperiod_pos.le
  rw [intervalIntegral.integral_of_le hl, h.loop_eq (hx u), fiber_byTime, tcoeff_apply hi]
  rfl

end Wrap

/-! ## Periodizing solutions -/

structure Start (x : Signal) : Prop where
  narrow : Narrow hours x
  zero : x 0 = 0

theorem Start.add (hx : Start x) (hy : Start y) : Start (x + y) :=
  ⟨hx.narrow.add hy.narrow, by rw [Pi.add_apply, hx.zero, hy.zero, add_zero]⟩

variable {A : COp WaveIx WaveIx} {S : ℝ → SOp WaveIx WaveIx}

theorem Start.act (hx : Start x) (hS : Columns hours S) : Start (tested S x) :=
  ⟨hS.act hx.narrow, by rw [tested, hx.zero, map_zero]⟩

omit [Tempo] in
theorem loc_columns [TimeAPI] (hA : LocalTime A S) {T} : Columns T S := by
  intro i
  refine ⟨(continuous_pi fun j => hA.cont j i).continuousOn, _, hA.finite_col i,
    fun t _ j hj => ?_⟩
  by_contra h
  exact hj ⟨t, h⟩

theorem Early.act (hx : Early x) (hS : Columns univ S) : Early (tested S x) :=
  ⟨hS.act hx.narrow, fun ht => by rw [tested, hx.vanishes ht, map_zero]⟩

theorem Early.on (hx : Early x) : Narrow hours x :=
  hx.narrow.mono (subset_univ _)

omit [Tempo] in
theorem loop_add (x y : Signal) : loop (x + y) = loop x + loop y :=
  map_add byTime _ _

theorem fade_add (x y : Signal) : fade (x+y) = fade x + fade y :=
  funext fun _ => smul_add ..

omit [Request] [Design] [Moment] [Tempo] in
theorem burst_zero (hx : Burst x) : x 0 = 0 := by
  have hc : IsClosed {t | x t = 0} :=
    isClosed_eq (continuousOn_univ.mp hx.continuousOn) continuous_const
  have hz : Iio 0 ⊆ {t | x t = 0} := fun t ht => hx.short t (fun h => not_lt_of_ge h.1 ht)
  exact closure_minimal hz hc (show (0:ℝ) ∈ closure (Iio 0) by simp)

namespace Wrap

variable (h : Wrap)
include h

theorem burst (hx : Burst x) : Early x := ⟨hx.toNarrow, fun ht =>
  hx.short _ (fun a => ht (h.window.start a))⟩

theorem start (hx : Burst x) : Start x :=
  ⟨(h.burst hx).on, burst_zero hx⟩

theorem faded (hx : Start x) : Early (fade x) := h.early_fade hx.narrow hx.zero

theorem fade_burst (hx : Burst x) : fade x = x := by
  funext t
  by_cases ht : t ∈ hours
  · rw [fade_eq x ht]
    by_cases hs : t ∈ Icc 0 (1/4)
    · rw [(h.early (t:=t) (by rarith [hs.2, h.late])).1, one_smul]
    rw [hx.short t hs, smul_zero]
  rw [(h.faded (h.start hx)).vanishes ht, (h.burst hx).vanishes ht]

theorem fade_act (S : ℝ → SOp WaveIx WaveIx) (hz : x 0 = 0) :
    fade (tested S x) = tested S (fade x) := by
  funext t
  by_cases ht : t ∈ hours
  · rw [fade_eq _ ht, tested, tested, fade_eq x ht, MatOp.ap_smul]
  have ha : tested S x 0 = 0 := by rw [tested, hz, map_zero]
  rw [h.fade_vanishes ha ht, tested, h.fade_vanishes hz ht, map_zero]

theorem act_faded [TimeAPI] (hx : Start x) (hA : LocalTime A S) :
    A (loop (fade x)) = loop (fade (tested S x)) := by
  rw [h.fade_act S hx.zero]
  exact h.loop_act (h.faded hx) hA

/-- Taper and periodize a solution of the forced equation with
a general error on the line. -/
theorem periodize [TimeAPI] (hA : LocalTime A S) {f e : Signal}
    (hx : Start x) (hf : Burst f) (he : Start e)
    (hd : PathDerivOn hours x (tested S x + f + e)) :
    frameOp 0 (loop (fade x)) =
        A (loop (fade x)) + loop f + loop (fade e) + loop (tip x) ∧
      Fits (full 1) (loop (fade x)) := by
  have hk := ((hx.act (loc_columns hA)).add (h.start hf)).add he
  obtain ⟨hd, hf'⟩ := h.loop_deriv (h.faded hx) ((h.faded hk).add (h.early_tip hx.narrow))
    (h.fade_deriv hx.zero hk.zero hd)
  refine ⟨?_, hf'⟩
  rw [hd, fade_add, fade_add, loop_add, loop_add, loop_add, h.fade_burst hf, h.act_faded hx hA]

end Wrap

/-! ## Some costs and exact properties -/

omit [Request] [Design] [Moment] [Tempo] in
theorem unit_rsmul {I : Type} {v : Arr I} {r : ℝ} (hv : Fits 1 v) (hr : |r| ≤ 1) :
    wnorm 1 (r • v) ≤ wnorm 1 v :=
  (hv.self.rsmul r).wnorm_le.trans (mul_le_of_le_one_left (wnorm_nonneg ..) hr)

theorem fade_bound (hx : Narrow hours x) {t} (ht : t ∈ hours) :
    wnorm 1 (fade x t) ≤ wnorm 1 (x t) := by
  rw [fade_eq x ht]
  exact unit_rsmul (hx.fits ht) (taper_le _)

namespace Wrap

variable (h : Wrap)
include h

theorem tip_bulk (hx : Narrow hours x) : bulk hours (tip x) ≤ bulk hours x := by
  refine (h.early_tip hx).on.bulk_mono hx h.window fun t ht => ?_
  rw [tip_eq x ht]
  exact unit_rsmul (hx.fits ht) (h.mild _)

theorem fade_bulk (hx : Start x) : bulk hours (fade x) ≤ bulk hours x :=
  (h.faded hx).on.bulk_mono hx.narrow h.window fun _ ht => fade_bound hx.narrow ht

theorem fade_mass (hx : Start x) : mass hours (fade x) ≤ mass hours x :=
  (h.faded hx).on.mass_mono hx.narrow h.window fun _ ht => fade_bound hx.narrow ht

theorem bulk_sq_le (hx : Narrow hours x) {a : ℝ} (ha : ∀ t ∈ hours, wnorm 1 (x t) ≤ a) :
    bulk hours x ^ 2 ≤ 2 * noon * a ^ 2 := by
  rw [bulk_sq]
  have ht : (∫ _t in hours, a ^ 2) = 2 * noon * a ^ 2 := by
    rw [setIntegral_const, hours, Real.volume_real_Icc, sub_zero]
    rw [max_eq_left (by rarith [h.pos]), smul_eq_mul]
  rw [← ht]
  exact setIntegral_mono_on (hx.sq_int h.window)
    (continuousOn_const.integrableOn_compact h.window.compact) measurableSet_Icc fun t ht =>
      pow_le_pow_left₀ (wnorm_nonneg ..) (ha t ht) _

end Wrap

omit [Tempo] in
theorem loop_miss {i : CIdx × WaveIx}
    (h : ∀ t, x t (i.1.2, i.2) = 0) : loop x i = 0 := by
  rcases i with ⟨⟨k, l⟩, i⟩
  change fiber k (loop x) (l, i) = 0
  have hz : (fun t => x (foldTime t) (l, i)) = 0 := funext fun _ => h _
  rw [loop, fiber_byTime, hz, map_zero]
  rfl

omit [Tempo] in
theorem loop_zero : loop 0 = 0 := by
  change byTime 0 = (0 : Wave); exact map_zero _

theorem fade_zero : fade 0 = 0 := funext fun _ => smul_zero _

end

/-!
# Parametrix clock and zones

Some bookkeeping, notably:

* comparing the interval of the parametrix with the years scale
* deterministic bands with margins for spectral shifts
* relative order of error allowances
-/

open scoped Ultra.Auction

open Micro RM Years Lamp Ultra Set

variable [Request] [Design]

namespace Tariff
attribute [scoped price_def] Optic.tau Optic.A Optic.nu Optic.rho
attribute [scoped price_def] angleRate binRate
end Tariff

open scoped Tariff Years.TimePrice

section

variable [Scene] [Sparse]

theorem huge : Huge 0 m⁻¹ := by
  intro x h
  obtain ⟨a, ha⟩ := std_zero_iff.mp h
  price [ha]

theorem hard_unit : 1 ≺[faint] m⁻¹ :=
  huge.one_strict

theorem soft_unit : M⁻¹ ≲[faint] 1 := by
  apply huge.bound_subpow_iff.mpr
  intro r hr h
  obtain ⟨a, ha⟩ := std_zero_iff.mp hr
  price [ha, h]

namespace Tariff
attribute [scoped price_rule faint] hard_unit
end Tariff

open scoped Tariff
variable [Pace] [Timing]

omit [Pace] [Timing] in
theorem log_fast : 1 ≺ chi * Real.log N := by price []

theorem sigma_small : Ev (0 < sigma ∧ sigma ≤ 1) := by price [Timing.rates]

theorem noon_grows : 1 ≺ noon := by unfold noon; price [sigma_small, log_fast]

theorem noon_short : Ev (10 * noon ≤ fullT) := by unfold noon fullT; price [sigma_small]

theorem noon_long (a : ℝ) : Ev (a ≤ noon) := by
  unfold noon
  price [sigma_small, log_fast]

theorem noon_sub : noon ≲[faint] 1 := by
  price [noon_short, noon_long 0, soft_unit, Timing.full]

theorem wrap : Ev Wrap := by
  obtain ⟨B, hB⟩ := exists_root_bound
  have hr : Ev (2 * noon < Yperiod / 4) := by
    price [noon_short, Timing.full, Yperiod_bounds]
  exact ((noon_long 1).and ((noon_long B).and hr)).mono fun h =>
    wrap_of_bounds hB h.1 h.2.1 h.2.2

end

/-! ## Frequency bands

The looser edges `Lamp.band` are convenient for the final, exactly
bandlimited wave. The observables live entirely in these bands with
some margin; at full duration we also use the sharper location implied
by `track`.

All spectral bounds on the evolution interval below allow application
of the exact reflection after testing with one of the observables — a
bounded shift in spatial frequency.
-/

section

variable [Moment]

def lo (hot : Bool) :=
  if hot then m⁻¹ * N ^ (-0.2 : ℝ) else N ^ (zed / 200)

def hi (hot : Bool) :=
  if hot then m⁻¹ * N ^ (0.3 * b) else m⁻¹ * N ^ (-0.09 : ℝ)

theorem band_eq (hot : Bool) : band hot = Icc (lo hot) (hi hot) := by cases hot <;> rfl

variable [Tempo]

structure BandRoom (hot : Bool) : Prop where
  sigma_pos : 0 < sigma
  low : 10 ^ 6 ≤ lo hot
  enter : 2 * lo hot ≤ Optic.weLow hot * Optic.rho / 10 ^ 6
  leave : 2 * (10 ^ 6 * Optic.weHigh hot) ≤ hi hot
  high : 100 * hi hot ≤ m⁻¹ ^ 2

theorem BandRoom.band {hot} (h : BandRoom hot)
    {t p q} (ht : t ∈ hours) (hp : p ∈ Cups.track hot (10 ^ 6) t)
    (h₁ : p ≤ 2 * q) (h₂ : q ≤ 2 * p) : q ∈ Lamp.band hot := by
  have he : Real.exp (-sigma * t) ≤ 1 := Real.exp_le_one_iff.mpr
    (mul_nonpos_of_nonpos_of_nonneg (neg_nonpos.mpr h.sigma_pos.le) ht.1)
  have hp' : p ≤ 10 ^ 6 * Optic.weHigh hot :=
    hp.2.trans (mul_le_of_le_one_right (mul_nonneg (by positivity) (Optic.weHigh_pos _).le) he)
  rw [band_eq]
  exact ⟨by rarith [h.enter, hp.1, h₁], by rarith [h.leave, hp', h₂]⟩

theorem BandRoom.shift {hot} (h : BandRoom hot)
    {t p q} (ht : t ∈ hours) (hp : p ∈ Cups.track hot (10 ^ 6) t)
    (hs : |q - p| ≤ 10) : q ∈ Lamp.band hot := by
  obtain ⟨hl, hr⟩ := abs_le.mp hs
  have hz := h.enter.trans hp.1
  exact h.band ht hp (by rarith [hl, hz, h.low]) (by rarith [hr, hz, h.low])

end

section

variable [Scene] [Sparse] [Pace] [Timing]

theorem bandRoom (hot : Bool) : Ev (BandRoom hot) := by
  have ha : Ev (10 ^ 6 ≤ lo hot ∧
      2 * lo hot ≤ Optic.weLow hot * Optic.rho / 10 ^ 6 ∧
      2 * (10 ^ 6 * Optic.weHigh hot) ≤ hi hot ∧
      100 * hi hot ≤ m⁻¹ ^ 2) := by
    cases hot <;>
      simp only [lo, hi, Optic.weLow, Optic.weHigh, Bool.false_eq_true, ↓reduceIte] <;> price []
  exact (sigma_small.and ha).mono fun ⟨⟨p, _⟩, a, b, c, d⟩ => ⟨p, a, b, c, d⟩

variable [Span]

omit [Sparse] in
theorem good (h : Ev (tT = fullT)) : GoodSpan :=
  ⟨(h.and Timing.full_ok).mono fun ⟨e, h⟩ => by
    rw [TimeOK, e]
    exact ⟨h, le_rfl⟩⟩

theorem slope (h : Ev (tT = fullT)) :
    Ev (∀ t ∈ Icc (-1) (3 * noon),
      P t = N ^ b * m⁻¹ * Real.exp (-sigma * t)) := by
  have := good h
  have hL : Ev (1 ≤ L) := by price []
  filter_upwards [h, Timing.room, Timing.full_P, noon_long 1, noon_short, hL]
    with i he hr hP hl hs hL t ht
  have hw : t ∈ hearth := by
    rw [hearth, he]
    exact ⟨by rarith [ht.1, hL], by rarith [ht.2, hl, hs, hL]⟩
  rw [hP he t, hr.slow_eq hw, neg_mul]

/-- Stronger spectral envelope for full duration. -/
theorem early_track (hot : Bool) (h : Ev (tT = fullT)) :
    Ev (∀ t ∈ hours, ∀ p ∈ Cups.track hot (10^6) t,
      p ≤ P t * N ^ (-0.8 * b)) := by
  have hq : Ev (10^6 * Optic.weHigh hot ≤ N ^ b * m⁻¹ * N ^ (-0.8 * b)) := by
    cases hot <;> simp only [Optic.weHigh, Bool.false_eq_true, ↓reduceIte] <;> price []
  filter_upwards [slope h, hq] with i hs hq t ht p hp
  rw [hs t ⟨by rarith [ht.1], by rarith [ht.1, ht.2]⟩, mul_right_comm]
  exact hp.2.trans (mul_le_mul_of_nonneg_right hq (Real.exp_pos _).le)

theorem shield (hot : Bool) (h : Ev (tT = fullT)) :
    Ev (∀ t ∈ hours, ∀ u, |foldTime (t-u)| ≤ d ^ (-4 : ℝ) →
      ∀ p ∈ Cups.track hot (10^6) t, p + 10 ≤ ceiling u) := by
  have := good h
  have hs : Ev (2 * 2 * N ^ (-0.8 * b) ≤ N ^ (-0.78 * b)) := by price []
  refine ev_forall.mpr fun t => ev_imp.mpr fun ht =>
    ev_forall.mpr fun u => ev_imp.mpr fun hu => ?_
  filter_upwards [ht, early_track hot h, bandRoom hot, Timing.drift t u hu, hs]
    with i ht he hb hd hs p hp
  calc p + 10
      ≤ p * 2 := by rarith [hb.enter.trans hp.1, hb.low]
    _ ≤ (2 * P u * N ^ (-0.8 * b)) * 2 :=
      mul_le_mul_of_nonneg_right ((he t ht p hp).trans (mul_le_mul_of_nonneg_right
        hd.1 (Real.rpow_nonneg N_pos.le _))) zero_le_two
    _ = P u * (2 * 2 * N ^ (-0.8 * b)) := by ring
    _ ≤ ceiling u := mul_le_mul_of_nonneg_left hs (P_pos _).le

theorem dawn (h : Ev (tT = fullT)) :
    Ev (∀ t ∈ Icc (-1) (3 * noon), m⁻¹ * N ^ (-4 * chi) ≤ P t) := by
  have ha : Ev (m⁻¹ * N ^ (-4 * chi) ≤ N ^ b * m⁻¹ * Real.exp (-sigma * (3 * noon))) := by
    unfold noon
    price [sigma_small]
  filter_upwards [ha, slope h, sigma_small] with i ha hP hs t ht
  rw [hP t ht]
  have hn : 0 ≤ N ^ b * m⁻¹ := mul_nonneg (Real.rpow_nonneg N_pos.le _)
    (inv_nonneg.mpr m_pos.le)
  exact ha.trans (mul_le_mul_of_nonneg_left (Real.exp_le_exp.mpr
    (mul_le_mul_of_nonpos_left ht.2 (neg_nonpos.mpr hs.1.le))) hn)

end

/-! ## Error and norm allowances

We use `budget` as an L² scale for right sides of equations.
This can be quite large in the hard band owing to the phase.
There is room to pay even its square for a full inverse frequency.
In fact, paying it for half an inverse frequency is enough to
reach `fee` — our internal error scale. -/

section

variable [Moment]

def fee (hot : Bool) := if hot then N ^ (-0.3 : ℝ) else launchError false

def budget (hot : Bool) := if hot then fee true * Real.sqrt (lo true) else 1

/-- Allowance used on the order-one observable. -/
def zfee (hot : Bool) :=
  N ^ (if hot then 0.15 else 10 ^ 12 * Optic.tau)

theorem launch_pos (hot : Bool) : 0 < launchError hot :=
  Real.rpow_pos_of_pos N_pos _

theorem fee_pos (hot : Bool) : 0 < fee hot := by
  unfold fee
  split
  · exact Real.rpow_pos_of_pos N_pos _
  exact launch_pos _

theorem error_pos (hot : Bool) : 0 < error hot :=
  Real.rpow_pos_of_pos N_pos _

theorem zfee_pos (hot : Bool) : 0 < zfee hot :=
  Real.rpow_pos_of_pos N_pos _

theorem lo_pos (hot : Bool) : 0 < lo hot := by
  rw [lo]
  split
  · exact mul_pos (inv_pos.mpr m_pos) (Real.rpow_pos_of_pos N_pos _)
  exact Real.rpow_pos_of_pos N_pos _

theorem budget_pos (hot : Bool) : 0 < budget hot := by
  rw [budget]
  split
  · exact mul_pos (fee_pos _) (Real.sqrt_pos.mpr (lo_pos _))
  exact zero_lt_one

end

section

variable [Scene] [Sparse]

theorem budget_range (hot : Bool) :
    Ev (1 ≤ budget hot ∧ budget hot ≤ fee hot * Real.sqrt (lo hot)) := by
  cases hot <;> simp only [budget, fee, lo, launchError, Bool.false_eq_true, ↓reduceIte] <;> price []

theorem fee_range (hot : Bool) :
    Ev (launchError hot ≤ fee hot ∧ fee hot ≤ 1) := by
  cases hot <;> simp only [fee, launchError, Bool.false_eq_true, ↓reduceIte] <;> price []

theorem fee_discount (hot : Bool) :
    N ^ (10000 * Years.eta) * fee hot ≺[faint] error hot := by
  cases hot <;>
    simp only [fee, error, launchError, Bool.false_eq_true, ↓reduceIte] <;> price []

theorem fee_small (hot : Bool) : fee hot ≺[faint] error hot := by
  price [fee_discount hot]

theorem zfee_room (hot : Bool) :
    Ev (N ^ (10 ^ 12 * Optic.tau) ≤ zfee hot) ∧
      zfee hot ≺[faint] N ^ (if hot then 0.18 else 10 ^ 13 * Optic.tau) := by
  cases hot <;> simp only [zfee, Bool.false_eq_true, ↓reduceIte] <;> price []

end

namespace Tariff

attribute [scoped price_rule fee] fee_pos
attribute [scoped price_rule budget] budget_pos
attribute [scoped price_rule lo] lo_pos
attribute [scoped price_rule launchError] launch_pos
attribute [scoped price_rule error] error_pos
attribute [scoped price_rule zfee] zfee_pos

end Tariff

/-! ## Signal estimates -/

section

variable {q : Budget} {a b d : Hy ℝ}

omit [Request] [Design] in
theorem sway (h : b ≲[q] d) (g : Ev (0 ≤ a ∧ a ≤ b)) : a ≲[q] d :=
  (q.of_bound (.of_le (g.mono fun t => t.1) (g.mono fun t => t.2))).trans h

omit [Request] [Design] in
theorem stack (ha : a ≲[q] d) (hb : b ≲[q] d) : a + b ≲[q] d := by aprice [ha, hb]

omit [Request] [Design] in
theorem times (ha : a ≲[q] d) (c : ℝ) : c * a ≲[q] d := by aprice [ha]

end

section

variable [Scene] [Pace]

/-- Signal of controlled slice energy. -/
structure Calm (x : Hy Signal) : Prop where
  narrow : Ev (Narrow hours x)
  energy : ∃ E : Hy ℝ, E ≲[faint] 1 ∧ Ev (∀ t ∈ hours, wnorm 1 (x t) ≤ E)

/-- Costs in two different norms on a path.
In use, these help with fixed-time energy and path estimates, respectively. -/
structure Cost (a b : Hy ℝ) (x : Hy Signal) : Prop where
  narrow : Ev (Narrow hours x)
  bite : mass hours x ≲[faint] a
  spill : bulk hours x ≲[faint] b

abbrev Quiet (hot : Bool) := Cost (fee hot) (budget hot)

namespace Cost

variable {a b : Hy ℝ} {x y : Hy Signal}

theorem weaken {c d : Hy ℝ} (h : Cost a b x)
    (hac : a ≲[faint] c) (hbd : b ≲[faint] d) : Cost c d x :=
  ⟨h.narrow, h.bite.trans hac, h.spill.trans hbd⟩

variable [Sparse] [Timing]

theorem via (h : Cost a b x)
    (hy : Ev (Narrow hours y ∧ ∀ t ∈ hours, wnorm 1 (y t) ≤ wnorm 1 (x t))) :
    Cost a b y :=
  ⟨hy.mono fun a => a.1,
    sway h.bite <| ((hy.and h.narrow).and wrap).mono fun ⟨⟨⟨u, f⟩, v⟩, w⟩ =>
      ⟨mass_nonneg .., u.mass_mono v w.window f⟩,
    sway h.spill <| ((hy.and h.narrow).and wrap).mono fun ⟨⟨⟨u, f⟩, v⟩, w⟩ =>
      ⟨bulk_nonneg .., u.bulk_mono v w.window f⟩⟩

theorem add (hx : Cost a b x) (hy : Cost a b y) : Cost a b (x+y) := by
  have e := (hx.narrow.and hy.narrow).and wrap
  exact ⟨e.mono fun ⟨⟨u, v⟩, _⟩ => u.add v,
    sway (stack hx.bite hy.bite) <| e.mono fun ⟨⟨u, v⟩, w⟩ => ⟨mass_nonneg .., u.mass_add v w.window⟩,
    sway (times (stack hx.spill hy.spill) 2) <|
      e.mono fun ⟨⟨u, v⟩, w⟩ => ⟨bulk_nonneg .., u.bulk_add v w.window⟩⟩

theorem burst (hx : Ev (Burst x)) (h : spanSize x ≲[faint] a) : Cost a a x :=
  ⟨hx.mono fun b => b.toNarrow.mono (subset_univ _),
    sway h <| hx.mono fun b =>
      ⟨mass_nonneg .., (b.mass_le _).trans (half_le_self (spanSize_nonneg _))⟩,
    sway h <| (hx.and wrap).mono fun ⟨b, w⟩ =>
      ⟨bulk_nonneg .., (b.bulk_eq w.window).le⟩⟩

theorem quiet_burst {hot : Bool} (hx : Ev (Burst x))
    (h : spanSize x ≲[faint] fee hot) : Quiet hot x :=
  (burst hx h).weaken (.refl _) <| sway (.refl _) <|
    ((fee_range hot).and (budget_range hot)).mono fun ⟨f, g⟩ =>
      ⟨(fee_pos _).le, f.2.trans g.1⟩

end Cost

variable {x y : Hy Signal}

theorem Calm.at_time (hx : Calm x) (t : Hy ℝ) (ht : Ev (t ∈ hours)) :
    wnorm 1 (x t) ≲[faint] 1 := by
  obtain ⟨_, ha, h⟩ := hx.energy
  exact sway ha ((ht.and h).mono fun ⟨t, e⟩ => ⟨wnorm_nonneg .., e _ t⟩)

theorem Calm.near (hx : Calm x) {a : Hy ℝ} (ha : a ≲[faint] 1)
    (h : Ev (Narrow hours y ∧ ∀ t ∈ hours, wnorm 1 (y t - x t) ≤ a)) :
    Calm y := by
  obtain ⟨E, hE, e⟩ := hx.energy
  refine ⟨h.mono fun p => p.1, a+E, stack ha hE, ?_⟩
  filter_upwards [h, e, hx.narrow] with i h e u t ht
  have b := (h.1.sub u).fits ht
  simpa only [sub_add_cancel] using
    (((b.self.mono (h.2 t ht)).add ((u.fits ht).self.mono (e t ht))).wnorm_le)

theorem Calm.spill [Sparse] [Timing] (hx : Calm x) : bulk hours x ≲[faint] 1 := by
  obtain ⟨E, hE, e⟩ := hx.energy
  have h : Ev (bulk hours x ^ 2 ≤ 2 * noon * E^2) :=
    ((wrap.and hx.narrow).and e).mono fun ⟨⟨w, u⟩, e⟩ => w.bulk_sq_le u e
  aprice [h, hE, noon_sub]

end

end
end

end OAI.MathematicalPhysics.VacuumCollapse.SmoothBranching.ADS.Front.Para
