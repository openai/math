module

public import OAI.MathematicalPhysics.VacuumCollapse.SmoothBranching.CodeCalendarScale
import OAI.MathematicalPhysics.VacuumCollapse.SmoothBranching.Ultra.Grow
import Mathlib.Analysis.SpecialFunctions.SmoothTransition
import Mathlib.Analysis.Calculus.IteratedDeriv.Lemmas
import Mathlib.Analysis.Calculus.Deriv.MeanValue

/-!
# Clock for the full calendar

Use a smooth interpolation between year wavelengths, transitioning in
the first half of each year. All derivatives are negligible.
-/

namespace OAI.MathematicalPhysics.VacuumCollapse.SmoothBranching

set_option autoImplicit false

public section

noncomputable section
open Filter
open scoped ContDiff Topology

section
namespace Calendar

variable (c : Calendar)

/-- Inverse half-duration of year y. -/
def speed (y : ℕ) : ℝ :=
  if c.stop.isSome then 0 else 2 / (c.startTime (y + 1) - c.startTime y)

theorem speed_pos [c.Runs] (y) : 0 < c.speed y := by
  rw [speed, stop_none]
  exact div_pos two_pos (sub_pos.mpr (c.startTime_strictMono (Nat.lt_succ_self _)))

/-- Local time coordinate during transition. -/
def elapsed (y : ℕ) (t : ℝ) : ℝ := c.speed y * (t - c.startTime y)

def blend (y : ℕ) (t : ℝ) : ℝ :=
  c.h y - (c.h y - c.h (y + 1)) * Real.smoothTransition (c.elapsed y t)

def smoothH (t : ℝ) := c.blend (c.year t) t

theorem elapsed_start (y) : c.elapsed y (c.startTime y) = 0 := by
  rw [elapsed, sub_self, mul_zero]

theorem elapsed_finish [c.Runs] (y) : c.elapsed y (c.startTime (y + 1)) = 2 := by
  rw [elapsed, speed, stop_none]
  exact div_mul_cancel₀ _ (sub_ne_zero.mpr (c.startTime_strictMono (Nat.lt_succ_self _)).ne')

theorem elapsed_strictMono [c.Runs] (y) : StrictMono (c.elapsed y) :=
  fun _ _ e => mul_lt_mul_of_pos_left (sub_lt_sub_right e _) (c.speed_pos _)

theorem speed_nonneg (y) : 0 ≤ c.speed y := by
  rcases c.mode with ⟨_, e⟩ | _run
  · rw [speed, e]; exact le_rfl
  exact (c.speed_pos _).le

theorem elapsed_monotone (y) : Monotone (c.elapsed y) :=
  fun _ _ h => mul_le_mul_of_nonneg_left (sub_le_sub_right h _) (c.speed_nonneg _)

theorem elapsed_mem {t} (hy : 0 < c.year t) : c.elapsed (c.year t) t ∈ Set.Ico 0 2 := by
  rcases c.mode with ⟨_, e⟩ | _run
  · simp only [elapsed, speed, e, Option.isSome_some, ↓reduceIte, zero_mul]
    exact ⟨le_rfl, two_pos⟩
  constructor
  · rw [← c.elapsed_start (c.year t)]
    exact (c.elapsed_strictMono _).monotone (c.startTime_le hy)
  · rw [← c.elapsed_finish (c.year t)]
    exact c.elapsed_strictMono _ (c.lt_startTime_succ t)

theorem gap_pos (y) : 0 < c.h y - c.h (y + 1) :=
  sub_pos.mpr (c.h_strictAnti (Nat.lt_succ_self _))

theorem blend_antitone (y) : Antitone (c.blend y) :=
  fun _ _ e => sub_le_sub_left (mul_le_mul_of_nonneg_left
    (Real.smoothTransition.monotone (c.elapsed_monotone y e)) (c.gap_pos _).le) _

theorem smoothH_lower (t) : c.h (c.year t + 1) ≤ c.smoothH t := by
  rw [smoothH, blend, le_sub_comm]
  exact mul_le_of_le_one_right (c.gap_pos _).le (Real.smoothTransition.le_one _)

theorem smoothH_upper (t) : c.smoothH t ≤ c.h (c.year t) :=
  sub_le_self _ (mul_nonneg (c.gap_pos _).le (Real.smoothTransition.nonneg _))

theorem smoothH_pos (t) : 0 < c.smoothH t :=
  (c.h_pos _).trans_le (c.smoothH_lower t)

theorem smoothH_antitone : Antitone c.smoothH := by
  intro t u e
  rcases (c.year_monotone e).eq_or_lt with he | hl
  · rw [smoothH, smoothH, he]
    exact c.blend_antitone _ e
  · exact (c.smoothH_upper u).trans
      ((c.h_strictAnti.antitone hl).trans (c.smoothH_lower t))

theorem smoothH_tendsto [c.Runs] : Tendsto c.smoothH atTop (𝓝 0) :=
  tendsto_of_tendsto_of_tendsto_of_le_of_le tendsto_const_nhds
    (c.tendsto_h.comp c.tendsto_year) (fun t => (c.smoothH_pos t).le) c.smoothH_upper

theorem smoothH_eventuallyEq (t) : c.smoothH =ᶠ[𝓝 t] c.blend (c.year t) := by
  rcases c.mode with ⟨_, e⟩ | _run
  · filter_upwards with s; rw [smoothH, c.year_stop e, c.year_stop e]
  generalize hy : c.year t = y
  obtain ⟨h0, h1⟩ := c.year_eq_iff.mp hy
  cases y with
  | zero =>
    filter_upwards [gt_mem_nhds h1] with s h
    rw [smoothH, c.year_eq_iff.mpr ⟨fun h => (Nat.lt_irrefl 0 h).elim, h⟩]
  | succ y =>
    have e : 1 < c.elapsed y t := by
      apply lt_of_lt_of_le _ ((c.elapsed_strictMono y).monotone (h0 (Nat.succ_pos _)))
      simpa only [elapsed_finish] using one_lt_two
    have cont : Continuous (c.elapsed y) :=
      continuous_const.mul (continuous_id.sub continuous_const)
    filter_upwards [gt_mem_nhds h1, cont.continuousAt.eventually (lt_mem_nhds e)] with s h he
    rcases le_or_gt (c.startTime (y + 1)) s with h' | h'
    · rw [smoothH, c.year_eq_iff.mpr ⟨fun _ => h', h⟩]
    · have a : c.startTime y ≤ s :=
        (c.elapsed_strictMono y).le_iff_le.mp ((c.elapsed_start y).trans_le
          (zero_le_one.trans he.le))
      have b : c.elapsed (y + 1) s ≤ 0 :=
        ((c.elapsed_strictMono (y + 1)) h').le.trans_eq (c.elapsed_start _)
      rw [smoothH, c.year_eq_iff.mpr ⟨fun _ => a, h'⟩, blend, blend,
        Real.smoothTransition.one_of_one_le he.le, Real.smoothTransition.zero_of_nonpos b,
        mul_one, mul_zero, sub_zero, sub_sub_cancel]

theorem smoothH_contDiff : ContDiff ℝ ∞ c.smoothH := by
  refine contDiff_iff_contDiffAt.mpr fun t => ?_
  have h : ContDiff ℝ ∞ (c.blend (c.year t)) :=
    contDiff_const.sub (contDiff_const.mul (Real.smoothTransition.contDiff.comp
      (contDiff_const.mul (contDiff_id.sub contDiff_const))))
  exact h.contDiffAt.congr_of_eventuallyEq (c.smoothH_eventuallyEq t)

private theorem smoothH_deriv (t) {n} (hn : 0 < n) :
    iteratedDeriv n c.smoothH t =
      -((c.h (c.year t) - c.h (c.year t + 1)) * (c.speed (c.year t) ^ n *
        iteratedDeriv n Real.smoothTransition (c.elapsed (c.year t) t))) := by
  have hs : ContDiff ℝ n Real.smoothTransition :=
    Real.smoothTransition.contDiff.of_le (WithTop.coe_le_coe.mpr le_top)
  rw [(c.smoothH_eventuallyEq t).iteratedDeriv_eq]
  unfold blend elapsed
  rw [iteratedDeriv_const_sub hn, iteratedDeriv_neg, iteratedDeriv_const_mul_field,
    iteratedDeriv_comp_sub_const _ (fun s => Real.smoothTransition (c.speed (c.year t) * s)),
    iteratedDeriv_comp_const_mul hs]

private theorem smoothH_sub (t u) :
    ∃ s, c.smoothH u - c.smoothH t = deriv c.smoothH s * (u - t) ∧ |s - t| ≤ |u - t| := by
  have mv := @exists_deriv_eq_slope c.smoothH
  have hc := c.smoothH_contDiff.continuous
  have hd := c.smoothH_contDiff.differentiable (by simp)
  rcases lt_trichotomy t u with h | rfl | h
  · obtain ⟨s, ⟨a, b⟩, e⟩ := mv h hc.continuousOn hd.differentiableOn
    refine ⟨s, ((eq_div_iff (sub_ne_zero.mpr h.ne')).mp e).symm, ?_⟩
    rw [abs_of_pos (sub_pos.mpr a), abs_of_pos (sub_pos.mpr h)]
    exact sub_le_sub_right b.le _
  · exact ⟨t, by rw [sub_self, sub_self, mul_zero], le_rfl⟩
  · obtain ⟨s, ⟨a, b⟩, e⟩ := mv h hc.continuousOn hd.differentiableOn
    refine ⟨s, ?_, ?_⟩
    · rw [← neg_sub t u, mul_neg, (eq_div_iff (sub_ne_zero.mpr h.ne')).mp e, neg_sub]
    · rw [abs_of_neg (sub_neg.mpr b), abs_of_neg (sub_neg.mpr h)]
      exact neg_le_neg (sub_le_sub_right a.le _)

end Calendar
end

namespace CPU
open scoped Ultra.Grow

open Ultra Ultra.Budget Param Cal

variable [Device]

instance deviceClock : Clock where
  yr := cal.year
  hc := cal.smoothH

theorem deviceClock_hc_tends [Running] : Ev (Tendsto hc atTop (𝓝 0)) :=
  .of_forall (by intro; exact cal.smoothH_tendsto)

theorem deviceClock_mono : Ev (Antitone hc) :=
  .of_forall (by intro; exact cal.smoothH_antitone)

theorem frozen_year [Frozen] [UIdx] (t : ℝ) : yr t = Y := cal.year_stop frozen_stop t

theorem frozen_hc [Frozen] [UIdx] (t : ℝ) : hc t = cal.h Y := by
  change cal.smoothH t = _
  simp [Calendar.smoothH, Calendar.blend, Calendar.elapsed, Calendar.speed,
    cal.year_stop frozen_stop, frozen_stop]

theorem frozen_late [Frozen] (t : Hy ℝ) : Late t :=
  late_Y.mono (.of_forall (frozen_year t).ge)

theorem deviceClock_late : ∃ t : Hy ℝ, Late t := by
  rcases running_or_frozen.symm with h | h
  · exact ⟨0, frozen_late _⟩
  exact ⟨cal.startTime Y,
    late_Y.mono (.of_forall (cal.year_startTime Y).ge)⟩

variable [DeviceOK]

theorem deviceClock_std_hc [Running] : Std YY hc := std_cal_running.map Calendar.smoothH
theorem deviceClock_std_yr [Running] : Std YY yr := std_cal_running.map Calendar.year

theorem hc_same_h (t : Hy ℝ) : hc t ≐[level YY] cal.h (cal.year t) := by
  constructor
  · exact Budget.Bound.of_le (.of_forall (cal.smoothH_pos t).le)
      (.of_forall (cal.smoothH_upper t))
  · have e : cal.h (cal.year t + 1) ≲[level YY] hc t :=
      Budget.Bound.of_le (.of_forall (cal.h_pos _).le) (.of_forall (cal.smoothH_lower t))
    exact (AliveYear.h_bound (.const 1) (.of_forall le_rfl)).trans e

variable [Scale] {t : Hy ℝ}

theorem aliveYear_iff_alive : AliveYear (cal.year t) ↔ Alive t := by
  unfold AliveYear Alive
  exact (and_congr Iff.rfl (and_congr Iff.rfl (by
    constructor <;> intro h <;> ugrow [h, hc_same_h t])))

theorem Alive.year (h : Alive t) : AliveYear (cal.year t) := aliveYear_iff_alive.mpr h

theorem AliveYear.alive (h : AliveYear (cal.year t)) : Alive t := aliveYear_iff_alive.mp h

theorem Alive.y_sub (h : Alive t) : ↑Y ≲[sub] 1 := by
  obtain ⟨n, hn, e⟩ := h.year.late
  have hy : ↑Y ≲[sub] (cal.year t : ℝ) + n :=
    Budget.Bound.of_le (.of_forall (Nat.cast_nonneg _))
      (e.mono (fun e => by exact_mod_cast e))
  exact hy.trans (((h.year.same_year.1.mono level_le_sub).trans h.ok.L_sub.1).add
    ((hn.map _).level_bound.mono level_le_sub))

theorem AliveYear.speed {y : Hy ℕ} (h : AliveYear y) : cal.speed y ≺[powb] 1 := by
  rcases running_or_frozen.symm with hf | hr
  · have e : Ev (cal.speed y = 0) := .of_forall (by intro; rw [Calendar.speed, frozen_stop]; rfl)
    ugrow [e]
  have e : Ev (cal.speed y = 2 / (cal.yearCycles y * cal.P)) :=
    .of_forall (by
      intro
      simp only [Calendar.speed, Calendar.stop_none, Option.isSome_none, Bool.false_eq_true,
        ↓reduceIte, Calendar.startTime, Calendar.time,
        Calendar.start_succ, Int.cast_add, Int.cast_natCast,
        add_mul, add_sub_cancel_left])
  have strict : 1 ≺[powb] ↑(cal.yearCycles y) :=
    fun g => h.next.one_strict_M ((Budget.Bound.of_le (.of_forall (Nat.cast_nonneg _))
      (.of_forall (Nat.cast_le.mpr (cal.M_succ_le_yearCycles y)))).trans g)
  have p : Ev (0 < cal.P) := .of_forall cal.P_pos
  ugrow [e, strict, p, (std_cal_P.map Inv.inv).level_bound.mono level_le_powb]

private theorem hc_deriv {n : Hy ℕ} (ht : Alive t) (hn : Std YY n) (hp : Ev (0 < n)) :
    iteratedDeriv n hc t ≺[powb] 1 := by
  let z : Hy ℝ := iteratedDeriv n Real.smoothTransition (cal.elapsed (cal.year t) t)
  have hz : z ≲[powb] 1 := by
    have hs := hn.map (fun n C => ∀ x ∈ Set.Icc 0 2, ‖iteratedDeriv n Real.smoothTransition x‖ ≤ C)
    obtain ⟨C, hC, e⟩ := hs.ev_exists.mp
      (.of_forall (isCompact_Icc.exists_bound_of_continuousOn
        ((@Real.smoothTransition.contDiff ⊤).continuous_iteratedDeriv n
          (WithTop.coe_le_coe.mpr le_top)).continuousOn))
    refine Budget.Bound.trans (.of_abs_le ?_) (hC.level_bound.mono level_le_powb)
    filter_upwards [e, ht.year.pos] with i e p
    exact (e _ (Set.Ico_subset_Icc_self (cal.elapsed_mem p))).trans (le_abs_self _)
  have hg : cal.h (cal.year t) - cal.h (cal.year t + 1) ≲[powb] 1 :=
    Budget.Bound.of_le (.of_forall (cal.gap_pos _).le)
      (.of_forall ((sub_le_self _ (cal.h_pos _).le).trans (cal.h_le_one _)))
  have hs : cal.speed (cal.year t) ^ n ≺[powb] 1 := by
    have small : Ev (cal.speed (cal.year t) ≤ 1) := by ugrow [ht.year.speed]
    have e : Ev (cal.speed (cal.year t) ^ n ∈ Set.Icc 0 (cal.speed (cal.year t))) := by
      filter_upwards [small, hp] with i s p
      exact ⟨pow_nonneg (cal.speed_nonneg _) _, pow_le_of_le_one (cal.speed_nonneg _) s p.ne'⟩
    exact fun f => ht.year.speed (f.trans
      (.of_le (e.mono fun h => h.1) (e.mono fun h => h.2)))
  have e : Ev (iteratedDeriv n hc t =
      -((cal.h (cal.year t) - cal.h (cal.year t + 1)) * (cal.speed (cal.year t) ^ n * z))) :=
    hp.mono fun p => cal.smoothH_deriv t p
  ugrow [e, hs, hg, hz]

private theorem hc_shift {u : Hy ℝ} (ht : Alive t) (e : u - t ≲[powb] 1) :
    Alive u ∧ hc u / hc t - 1 ≺[powb] 1 := by
  refine ⟨(ht.year.time_shift e).alive, ?_⟩
  have g : Ev (∃ s, hc u - hc t = deriv hc s * (u - t) ∧ |s - t| ≤ |u - t|) :=
    .of_forall (cal.smoothH_sub t u)
  obtain ⟨s, he⟩ := ev_exists.mp g
  have hs : Alive s :=
    (ht.year.time_shift ((Budget.Bound.of_abs_le (he.mono And.right)).trans e)).alive
  have d : deriv hc s ≺[powb] 1 := by
    simpa only [iteratedDeriv_one] using hc_deriv hs (.const 1) (.of_forall Nat.zero_lt_one)
  have ok : hh ≐[powb] 1 := by
    simpa only [Real.rpow_one] using ht.ok.powb_rpow (.const 1)
  have a : Ev (hc u / hc t - 1 = deriv hc s * (u - t) / hc t) := by
    filter_upwards [he] with i hi
    have nz : hc t ≠ 0 := (cal.smoothH_pos _).ne'
    rw [← hi.1, sub_div, div_self nz]
  ugrow [a, d, e, ht.same, level_le_powb, ok]

instance deviceClockOK : ClockOK where
  mono_yr := .of_forall (by intro; exact cal.year_monotone)
  hc_smooth := .of_forall cal.smoothH_contDiff
  hc_positive := .of_forall cal.smoothH_pos
  hc_tiny {t} h := by
    change LateYear (cal.year t) at h
    refine h.tiny_h.of_le_level ?_ (.of_forall (inv_pos.mpr (cal.smoothH_pos t)))
    exact Budget.Bound.of_le (.of_forall (inv_pos.mpr (cal.h_pos _)).le)
      (.of_forall (inv_anti₀ (cal.smoothH_pos t) (cal.smoothH_upper t)))
  hc_deriv := hc_deriv
  hc_shift := hc_shift

end CPU

end
end

end OAI.MathematicalPhysics.VacuumCollapse.SmoothBranching
