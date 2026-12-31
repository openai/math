module

public import OAI.MathematicalPhysics.VacuumCollapse.SmoothBranching.StabHaBasic
public import OAI.MathematicalPhysics.VacuumCollapse.SmoothBranching.PDE.ClipRad
public import OAI.MathematicalPhysics.VacuumCollapse.SmoothBranching.AnalysisDeep
import OAI.MathematicalPhysics.VacuumCollapse.SmoothBranching.RealArith
import Mathlib.Analysis.Calculus.ContDiff.Deriv
import Mathlib.MeasureTheory.Integral.Pi
import Mathlib.MeasureTheory.Integral.IntervalIntegral.FundThmCalculus

/-! # Pulses for the rolling scale compensator

Elementary functions with explicit support and mass, built for computational
feasibility as well as for smoothness.
-/

namespace OAI.MathematicalPhysics.VacuumCollapse.SmoothBranching.Ha

set_option autoImplicit false

@[expose] public section

noncomputable section

open Filter Set MeasureTheory
open scoped ContDiff Topology

open scoped RealArith

structure Roll where
  T : ℝ
  reps : ℕ

namespace Roll

open PDE

/-- A smooth transition from 0 to 1 on a prescribed interval. -/
def step (a b t : ℝ) : ℝ := Real.smoothTransition ((t - a) / (b - a))

lemma smooth_step (a b : ℝ) : ContDiff ℝ ∞ (step a b) :=
  Real.smoothTransition.contDiff.comp ((contDiff_id.sub contDiff_const).div_const _)

lemma smooth_deriv_step (a b : ℝ) : ContDiff ℝ ∞ (deriv (step a b)) :=
  (smooth_step a b).deriv'

lemma deriv_step (a b t : ℝ) : deriv (step a b) t =
    deriv Real.smoothTransition ((t - a) / (b - a)) / (b - a) := by
  have hs := (Real.smoothTransition.contDiff.differentiable (n := ∞) (by simp)
    ((t - a) / (b - a))).hasDerivAt
  simpa only [mul_one_div] using!
    (hs.comp t (((hasDerivAt_id' t).sub_const a).div_const (b - a))).deriv

section
variable {a b : ℝ} (h : a < b)
include h

lemma step_zero {t : ℝ} (ht : t ≤ a) : step a b t = 0 :=
  Real.smoothTransition.zero_of_nonpos (div_nonpos_of_nonpos_of_nonneg
    (sub_nonpos.mpr ht) (sub_nonneg.mpr h.le))

lemma step_one {t : ℝ} (ht : b ≤ t) : step a b t = 1 :=
  Real.smoothTransition.one_of_one_le ((one_le_div (sub_pos.mpr h)).mpr
    (sub_le_sub_right ht a))

lemma deriv_step_left {t : ℝ} (ht : t < a) : deriv (step a b) t = 0 := by
  have : step a b =ᶠ[𝓝 t] fun _ => 0 :=
    (gt_mem_nhds ht).mono fun _ hz => step_zero h hz.le
  rw [this.deriv_eq, deriv_const]

lemma deriv_step_right {t : ℝ} (ht : b < t) : deriv (step a b) t = 0 := by
  have : step a b =ᶠ[𝓝 t] fun _ => 1 :=
    (lt_mem_nhds ht).mono fun _ hz => step_one h hz.le
  rw [this.deriv_eq, deriv_const]

lemma mem_step {t : ℝ} (ht : deriv (step a b) t ≠ 0) : t ∈ Icc a b :=
  ⟨le_of_not_gt (fun hx => ht (deriv_step_left h hx)),
   le_of_not_gt (fun hx => ht (deriv_step_right h hx))⟩

lemma integral_step {s t : ℝ} (hs : s ≤ a) (ht : b ≤ t) :
    ∫ x in Icc s t, deriv (step a b) x = 1 := by
  rw [integral_Icc_eq_integral_Ioc, ← intervalIntegral.integral_of_le
    (hs.trans (h.le.trans ht)), intervalIntegral.integral_eq_sub_of_hasDerivAt
      (fun x _ => ((smooth_step a b).differentiable (by simp) x).hasDerivAt)
      ((smooth_deriv_step a b).continuous.intervalIntegrable _ _),
    step_one h ht, step_zero h hs, sub_zero]

lemma integral_step_full : ∫ x, deriv (step a b) x = 1 := by
  have hv (t : ℝ) (ht : t ∉ Icc a b) : deriv (step a b) t = 0 :=
    not_not.mp fun hne => ht (mem_step h hne)
  rw [← setIntegral_eq_integral_of_forall_compl_eq_zero hv, integral_step h le_rfl le_rfl]

end

/-! ## Spatial averaging -/

def bump (x : V 3) : ℝ := ∏ i, deriv (step 0 (1 / 32)) (x i)

private lemma bump_zero (x : V 3) (hx : 1 / 32 < ‖x‖) : bump x = 0 := by
  contrapose! hx
  refine (pi_norm_le_iff_of_nonneg (by rarith)).mpr fun i => ?_
  have h := mem_step (by rarith : (0 : ℝ) < 1 / 32)
    ((Finset.prod_ne_zero_iff.mp hx) i (Finset.mem_univ i))
  exact (Real.norm_of_nonneg h.1).trans_le h.2

def kernel : V 3 → ℝ := periodize bump

lemma smooth_kernel : ContDiff ℝ ∞ kernel :=
  contDiff_periodize
    (contDiff_prod fun i _ => (smooth_deriv_step 0 (1 / 32)).comp (contDiff_apply ℝ ℝ i))
    (by rarith) bump_zero

lemma isPeriodic_kernel : IsPeriodic kernel := isPeriodic_periodize _

lemma kernel_eq {x : V 3} (hx : ‖x‖ < 1 - 1 / 32) : kernel x = bump x :=
  periodize_eq' (by rarith) bump_zero hx

lemma kernel_radius {x : V 3} (hx : ‖x‖ ≤ 1 / 2) (hne : kernel x ≠ 0) :
    rad x ≤ 1 / 16 := by
  rw [kernel_eq (by rarith [hx])] at hne
  have h : ‖x‖ ≤ 1 / 32 := le_of_not_gt fun h => hne (bump_zero x h)
  have hs : Real.sqrt 3 < 2 :=
    (Real.sqrt_lt (by rarith) (by rarith)).mpr (by rarith)
  apply (rad_le x).trans
  push_cast
  rarith [hs * norm_nonneg x, h]

lemma integral_kernel : ∫ x in {x | ‖x‖ ≤ 1 / 2}, kernel x = 1 := by
  have e : EqOn kernel bump {x | ‖x‖ ≤ 1 / 2} :=
    fun _ (hx : ‖_‖ ≤ 1 / 2) => kernel_eq (by rarith [hx])
  have h (x : V 3) (hx : x ∉ {x | ‖x‖ ≤ 1 / 2}) : bump x = 0 :=
    bump_zero x (lt_trans (by rarith) (lt_of_not_ge hx))
  rw [setIntegral_congr_fun (isClosed_le continuous_norm continuous_const).measurableSet e,
    setIntegral_eq_integral_of_forall_compl_eq_zero h]
  exact (integral_fintype_prod_volume_eq_prod (fun _ : Fin 3 => deriv (step 0 (1 / 32)))).trans
    (Finset.prod_eq_one fun _ _ => integral_step_full (by rarith))

/-! ## Time pulses

One long period of length T consists of `reps` cells, each of length `span`.
Our compensator only senses and actuates during the last cell. We use zero-based
cell and period indexing; both are signed.
-/

variable (r : Roll)

def span : ℝ := r.T / r.reps

/-- Index of the last short cell of a long period. -/
def last (j : ℤ) : ℤ := (j + 1) * r.reps - 1

/-- A phase in the last cell of a long period, in eighths of the cell. -/
def eighth (x : ℝ) : ℝ := r.T - r.span + x * r.span / 8

def hear : ℝ → ℝ := step (r.eighth 1) (r.eighth 3)
def rise : ℝ → ℝ := step (r.eighth 5) (r.eighth 7)
def sense (t : ℝ) : ℝ := deriv r.hear (phase r.T t)
def rate (t : ℝ) : ℝ := deriv r.rise (phase r.T t)

/-- Scale history with prescribed values at long period ends. The change during a
period uses a single transition after sensing is finished. -/
def trail (b : ℤ → ℝ) : ℝ → ℝ :=
  cycleGlue r.T fun j t => b (j - 1) + r.rise t * (b j - b (j - 1))

structure Valid : Prop where
  pos : 0 < r.T
  reps_pos : 0 < r.reps

lemma smooth_rise : ContDiff ℝ ∞ r.rise := smooth_step _ _

namespace Valid
variable {r : Roll} (h : r.Valid)
include h

lemma span_pos : 0 < r.span := div_pos h.pos (Nat.cast_pos.mpr h.reps_pos)

lemma span_le : r.span ≤ r.T :=
  div_le_self h.pos.le (by exact_mod_cast h.reps_pos)

lemma reps_span : r.reps * r.span = r.T :=
  mul_div_cancel₀ _ (Nat.cast_pos.mpr h.reps_pos).ne'

lemma last_start (j : ℤ) : r.last j * r.span = j * r.T + r.T - r.span := by
  unfold last
  push_cast
  rarith [h.reps_span * ((j : ℝ) + 1)]

lemma eighth_mono : StrictMono r.eighth :=
  fun _ _ hx => add_lt_add_right
    ((div_lt_div_iff_of_pos_right (by rarith)).mpr (mul_lt_mul_of_pos_right hx h.span_pos)) _

lemma hear_gap : r.eighth 1 < r.eighth 3 := h.eighth_mono (by rarith)
lemma rise_gap : r.eighth 5 < r.eighth 7 := h.eighth_mono (by rarith)

lemma rise_zero {t : ℝ} (ht : t ≤ r.eighth 5) : r.rise t = 0 :=
  step_zero h.rise_gap ht

lemma rise_one {t : ℝ} (ht : r.eighth 7 ≤ t) : r.rise t = 1 :=
  step_one h.rise_gap ht

private lemma rise_start : r.span / 8 ≤ r.eighth 5 := by
  unfold eighth; rarith [h.span_pos, h.span_le]

private lemma unfold_glue {f : ℤ → ℝ → ℝ}
    (match_seam : ∀ j, ∀ t ∈ Ioo (-(r.span / 8)) (r.span / 8),
      f j (r.T + t) = f (j + 1) t)
    (j : ℤ) {t : ℝ} (ht : t ∈ Ioo (-(r.span / 8)) (r.T + r.span / 8)) :
    cycleGlue r.T f (j * r.T + t) = f j t := by
  obtain ht' | ht' := lt_or_ge t 0
  · rw [show j * r.T + t = ((j - 1 : ℤ) : ℝ) * r.T + (r.T + t) by push_cast; rarith,
        cycleGlue_mul_add, match_seam, sub_add_cancel]
    · exact ⟨ht.1, by rarith [h.span_pos, ht']⟩
    · exact ⟨by rarith [h.span_le, h.span_pos, ht.1], by rarith [ht']⟩
  obtain ht'' | ht'' := lt_or_ge t r.T
  · exact cycleGlue_mul_add _ _ ⟨ht', ht''⟩
  · rw [show j * r.T + t = ((j + 1 : ℤ) : ℝ) * r.T + (t - r.T) by push_cast; rarith,
        cycleGlue_mul_add, ← match_seam, add_sub_cancel]
    · exact ⟨by rarith [h.span_pos, ht''], by rarith [ht.2]⟩
    · exact ⟨by rarith [ht''], by rarith [h.span_le, h.span_pos, ht.2]⟩

private lemma local_formula {f : ℤ → ℝ → ℝ} {g : ℝ → ℝ}
    (hfg : ∀ (j : ℤ) {u}, u ∈ Ioo (-(r.span / 8)) (r.T + r.span / 8) →
      g (j * r.T + u) = f j u) (t : ℝ) :
    let j := cycle r.T t
    g =ᶠ[𝓝 t] fun s => f j (s - j * r.T) := by
  intro j
  have hp := phase_mem h.pos t
  have ht : phase r.T t ∈ Ioo (-(r.span / 8)) (r.T + r.span / 8) :=
    ⟨by rarith [hp.1, h.span_pos], by rarith [hp.2, h.span_pos]⟩
  have hct : Continuous (fun s => s - j * r.T) := continuous_id.sub continuous_const
  filter_upwards [hct.continuousAt (x := t)
    (isOpen_Ioo.mem_nhds ht)] with s hs
  exact (congrArg g (add_sub_cancel (j * r.T) s).symm).trans (hfg _ hs)

private lemma smooth_of_cycle {f : ℤ → ℝ → ℝ} {g : ℝ → ℝ}
    (hfg : ∀ (j : ℤ) {u}, u ∈ Ioo (-(r.span / 8)) (r.T + r.span / 8) →
      g (j * r.T + u) = f j u)
    (hf : ∀ j, ContDiff ℝ ∞ (f j)) : ContDiff ℝ ∞ g :=
  contDiff_iff_contDiffAt.mpr fun t =>
    ((hf (cycle r.T t)).comp (contDiff_id.sub contDiff_const)).contDiffAt.congr_of_eventuallyEq
      (h.local_formula hfg t)

lemma sense_eq (j : ℤ) {t : ℝ} (ht : t ∈ Ioo (-(r.span / 8)) (r.T + r.span / 8)) :
    r.sense (j * r.T + t) = deriv r.hear t := by
  refine h.unfold_glue (f := fun _ => deriv r.hear) ?_ j ht
  intro _ s hs
  exact (deriv_step_right h.hear_gap (by unfold eighth; rarith [hs.1, h.span_pos])).trans
    (deriv_step_left h.hear_gap (by unfold eighth; rarith [hs.2, h.span_le])).symm

lemma rate_eq (j : ℤ) {t : ℝ} (ht : t ∈ Ioo (-(r.span / 8)) (r.T + r.span / 8)) :
    r.rate (j * r.T + t) = deriv r.rise t := by
  refine h.unfold_glue (f := fun _ => deriv r.rise) ?_ j ht
  intro _ s hs
  exact (deriv_step_right h.rise_gap (by unfold eighth; rarith [hs.1])).trans
    (deriv_step_left h.rise_gap (hs.2.trans_le h.rise_start)).symm

lemma trail_eq (b : ℤ → ℝ) (j : ℤ) {t : ℝ}
    (ht : t ∈ Ioo (-(r.span / 8)) (r.T + r.span / 8)) :
    r.trail b (j * r.T + t) = b (j - 1) + r.rise t * (b j - b (j - 1)) := by
  unfold trail
  refine h.unfold_glue ?_ j ht
  intro i s hs
  rw [h.rise_one (by unfold eighth; rarith [hs.1]),
      h.rise_zero (hs.2.le.trans h.rise_start), one_mul, zero_mul,
      add_zero, add_sub_cancel, add_sub_cancel_right]

lemma smooth_sense : ContDiff ℝ ∞ r.sense :=
  h.smooth_of_cycle (f := fun _ => deriv r.hear) h.sense_eq (fun _ => smooth_deriv_step _ _)

lemma smooth_rate : ContDiff ℝ ∞ r.rate :=
  h.smooth_of_cycle (f := fun _ => deriv r.rise) h.rate_eq (fun _ => smooth_deriv_step _ _)

lemma smooth_trail (b : ℤ → ℝ) : ContDiff ℝ ∞ (r.trail b) :=
  h.smooth_of_cycle (f := fun j t => b (j - 1) + r.rise t * (b j - b (j - 1))) (h.trail_eq b)
    (fun _ => contDiff_const.add ((smooth_step _ _).mul contDiff_const))

lemma deriv_trail (b : ℤ → ℝ) (t : ℝ) :
    deriv (r.trail b) t = r.rate t * (b (cycle r.T t) - b (cycle r.T t - 1)) := by
  let j := cycle r.T t
  have he := h.local_formula (f := fun i u => b (i - 1) + r.rise u * (b i - b (i - 1)))
    (h.trail_eq b) t
  rw [he.deriv_eq]
  have hr := ((r.smooth_rise.differentiable (by simp)) (t - j * r.T)).hasDerivAt
  simpa only [mul_one] using!
    (((hr.comp t ((hasDerivAt_id' t).sub_const _)).mul_const
      (b j - b (j - 1))).const_add (b (j - 1))).deriv

/-- Sense support in absolute time; margins to the cell edges and midpoint. -/
lemma sense_window {t : ℝ} (ht : r.sense t ≠ 0) :
    let a := r.last (cycle r.T t) * r.span
    t ∈ Icc (a + r.span / 8) (a + 3 * r.span / 8) := by
  change t ∈ Icc (_ + _) (_ + _)
  rw [h.last_start]
  have hp := mem_step h.hear_gap (t := phase r.T t) ht
  unfold phase eighth at hp
  exact ⟨by rarith [hp.1], by rarith [hp.2]⟩

lemma rate_window {t : ℝ} (ht : r.rate t ≠ 0) :
    let a := r.last (cycle r.T t) * r.span
    t ∈ Icc (a + 5 * r.span / 8) (a + 7 * r.span / 8) := by
  change t ∈ Icc (_ + _) (_ + _)
  rw [h.last_start]
  have hp := mem_step h.rise_gap (t := phase r.T t) ht
  unfold phase eighth at hp
  exact ⟨by rarith [hp.1], by rarith [hp.2]⟩

lemma trail_sense (b : ℤ → ℝ) {t : ℝ} (ht : r.sense t ≠ 0) :
    r.trail b t = b (cycle r.T t - 1) := by
  have hp := mem_step h.hear_gap (t := phase r.T t) ht
  simp only [trail, cycleGlue,
    h.rise_zero (hp.2.trans (h.eighth_mono (by rarith)).le), zero_mul, add_zero]

lemma cycle_div (t : ℝ) : cycle r.span t / r.reps = cycle r.T t := by
  unfold cycle
  rw [← Int.floor_div_natCast, div_div, mul_comm r.span, h.reps_span]

lemma last_div (j : ℤ) : r.last j / r.reps = j := by
  have hp : 0 < (r.reps : ℤ) := by exact_mod_cast h.reps_pos
  rw [last, add_mul, one_mul, Int.ediv_eq_iff_of_pos hp]
  omega

lemma sense_cell {t : ℝ} (ht : r.sense t ≠ 0) :
    cycle r.span t = r.last (cycle r.T t) :=
  (cycle_eq_iff h.span_pos).mpr
    ⟨by rarith [(h.sense_window ht).1, h.span_pos],
     by rarith [(h.sense_window ht).2, h.span_pos]⟩

lemma rate_cell {t : ℝ} (ht : r.rate t ≠ 0) :
    cycle r.span t = r.last (cycle r.T t) :=
  (cycle_eq_iff h.span_pos).mpr
    ⟨by rarith [(h.rate_window ht).1, h.span_pos],
     by rarith [(h.rate_window ht).2, h.span_pos]⟩

lemma phase_add_period (t : ℝ) : phase r.T (t + r.T) = phase r.T t := by
  have : t + r.T = ((cycle r.T t + 1 : ℤ) : ℝ) * r.T + phase r.T t := by
    unfold phase; push_cast; rarith
  rw [this, phase_mul_add _ (phase_mem h.pos t)]

lemma sense_periodic : Function.Periodic r.sense r.T :=
  fun _ => congrArg (deriv r.hear) (h.phase_add_period _)

lemma rate_periodic : Function.Periodic r.rate r.T :=
  fun _ => congrArg (deriv r.rise) (h.phase_add_period _)

lemma integral_sense (j : ℤ) {b : ℝ}
    (hb : b ∈ Icc (r.last j * r.span + r.span / 2) (r.last j * r.span + r.span)) :
    ∫ t in Icc (r.last j * r.span) b, r.sense t = 1 := by
  let a := r.last j * r.span
  have ha : a = j * r.T + r.T - r.span := h.last_start j
  have hab : a ≤ b := by unfold a; rarith [hb.1, h.span_pos]
  have hd (t : ℝ) (ht : t ∈ uIcc a b) :
      HasDerivAt (fun x => r.hear (x - j * r.T)) (r.sense t) t := by
    rw [uIcc_of_le hab] at ht
    have him : t - j * r.T ∈ Ioo (-(r.span / 8)) (r.T + r.span / 8) :=
      ⟨by rarith [ht.1, ha, h.span_le, h.span_pos],
       by rarith [ht.2, h.last_start j, hb.2, h.span_pos]⟩
    have he := h.sense_eq j him
    rw [add_sub_cancel] at he
    rw [he]
    have hs : ContDiff ℝ ∞ r.hear := smooth_step _ _
    simpa only [mul_one] using! ((hs.differentiable (by simp) (t - j * r.T)).hasDerivAt.comp t
      ((hasDerivAt_id' t).sub_const (j * r.T)))
  rw [integral_Icc_eq_integral_Ioc, ← intervalIntegral.integral_of_le hab,
    intervalIntegral.integral_eq_sub_of_hasDerivAt hd
      (h.smooth_sense.continuous.intervalIntegrable _ _)]
  unfold hear
  rw [step_one h.hear_gap, step_zero h.hear_gap, sub_zero]
  · unfold eighth; rarith [ha, h.span_pos]
  · unfold eighth; rarith [h.last_start j, hb.1, h.span_pos]

end Valid
end Roll

/-! ## Setup interface (Ha, Cg2.2) -/

def Setup.roll (s : Setup) (P : ℝ) : Roll := ⟨P, s.reps P⟩

lemma Setup.Periodic.roll_valid {s : Setup} {P : ℝ} (h : s.Periodic P) :
    (s.roll P).Valid := by
  refine ⟨h.pos, Nat.pos_of_ne_zero ?_⟩
  change s.reps P ≠ 0
  intro hn
  have hr := h.reps
  rw [hn, Nat.cast_zero, zero_mul] at hr
  exact h.pos.ne hr

lemma Setup.Periodic.roll_span {s : Setup} {P : ℝ} (h : s.Periodic P) :
    (s.roll P).span = s.span :=
  (div_eq_iff (Nat.cast_pos.mpr h.roll_valid.reps_pos).ne').mpr
    (h.reps.symm.trans (mul_comm _ _))

namespace Roll
open EAlg
variable (r : Roll)

def slot : Ten ℝ := Pi.single (ix 1 1) 1

def recv : Ground (Ten ℝ) := fun t x => (r.sense t * kernel x) • slot

def send : Ground (Vec ℝ) := fun t _ => (2 * r.rate t) • Pi.single 0 1

def bias (δ : ℤ → ℝ) (n : ℤ) : ℝ :=
  if n = r.last (n / r.reps) then δ (n / r.reps) else 0

def paint (δ : ℤ → ℝ) : Paint :=
  { Paint.basic (-1) with recv := r.recv, send := r.send, bias := r.bias δ }

/-- Shrink with scale compensation. Use with matching span, no allocator channels. -/
def scene (s : Setup) (δ : ℤ → ℝ) : Scene := ⟨s, r.paint δ, 0⟩

/-- Scale reading for this long period, before bias subtraction. -/
def listen (u : Ground (Ten ℝ)) (j : ℤ) : ℝ :=
  sample r.span (r.last j) fun t x => r.recv t x ⬝ᵥ u t x

/-- Adjust a variation of the metric by a pure scale term. Up to the sensing
stage subtract the *preceding* listen value; then transition to the new one. -/
def adjust (u : Ground (Ten ℝ)) : Ground (Ten ℝ) :=
  fun t x => u t x - r.trail (r.listen u) t • slot

variable {r : Roll}

lemma sense_ne {t : ℝ} {x : V 3} (hx : r.recv t x ≠ 0) : r.sense t ≠ 0 :=
  fun he => hx (by rw [recv, he, zero_mul, zero_smul])

lemma recv_radius {t : ℝ} {x : V 3} (hx : x ∈ cube) (hne : r.recv t x ≠ 0) :
    rad x ≤ 1 / 16 := by
  rw [cube, Metric.mem_closedBall, dist_zero_right] at hx
  exact kernel_radius hx (fun he => hne (by rw [recv, he, mul_zero, zero_smul]))

lemma rate_ne {t : ℝ} {x : V 3} (hx : r.send t x ≠ 0) : r.rate t ≠ 0 :=
  fun he => hx (by rw [send, he, mul_zero, zero_smul])

lemma recv_space (r : Roll) : PDE.PerOn univ r.recv.uncurry := by
  apply PDE.PerOn.mk
  intro x _ n
  rw [Ground.uncurry, Ground.uncurry, recv, recv,
      PDE.time_add_latt4, PDE.sp_add_latt4, isPeriodic_kernel.add_latt]

lemma send_space (r : Roll) : PDE.PerOn univ r.send.uncurry := by
  apply PDE.PerOn.mk
  intro x _ n
  simp only [Ground.uncurry, send, PDE.time_add_latt4]

namespace Valid
variable (h : r.Valid)
include h

lemma bias_last (δ : ℤ → ℝ) (j : ℤ) : r.bias δ (r.last j) = δ j := by
  rw [bias, h.last_div, ite_eq_left rfl]

lemma smooth_recv : ContDiff ℝ ∞ r.recv.uncurry := by
  have hs : ContDiff ℝ ∞ (sp : V 4 → V 3) :=
    contDiff_pi.mpr fun i => contDiff_apply ℝ ℝ i.succ
  exact ((h.smooth_sense.comp (contDiff_apply ℝ ℝ 0)).mul
    (smooth_kernel.comp hs)).smul contDiff_const

lemma smooth_send : ContDiff ℝ ∞ r.send.uncurry :=
  (contDiff_const.mul (h.smooth_rate.comp (contDiff_apply ℝ ℝ 0))).smul contDiff_const

lemma recv_periodic : Function.Periodic r.recv r.T :=
  fun t => funext fun x => by simp only [recv, h.sense_periodic t]

lemma send_periodic : Function.Periodic r.send r.T :=
  fun t => funext fun x => by simp only [send, h.rate_periodic t]

lemma timed {s : Setup} (hs : s.span = r.span) {p : ℝ} (ht : s.Timed p)
    (hp : p ≤ r.span / 8) (δ : ℤ → ℝ) : (r.scene s δ).Timed p := by
  refine ⟨ht, ?_, ?_⟩
  · change Early s.span p r.recv
    rw [hs]
    intro t x he
    change t - cycle r.span t * r.span ∈ _
    have hne := sense_ne he
    rw [h.sense_cell hne]
    have hw := h.sense_window hne
    exact ⟨by rarith [hp, hw.1], by rarith [hp, hw.2]⟩
  · change Late s.span p r.send
    rw [hs]
    intro t x he
    change t - cycle r.span t * r.span ∈ _
    have hne := rate_ne he
    rw [h.rate_cell hne]
    have hw := h.rate_window hne
    exact ⟨by rarith [hp, hw.1], by rarith [hp, hw.2]⟩

lemma sense_first {n : ℤ} {t : ℝ} (ht : t ∈ first r.span n) (hne : r.sense t ≠ 0) :
    n = r.last (n / r.reps) := by
  have hn := (cycle_eq_iff h.span_pos).mpr
    (show t ∈ Ico (n * r.span) (n * r.span + r.span) from
      ⟨ht.1, by rarith [ht.2, h.span_pos]⟩)
  rw [← hn, h.cycle_div]
  exact h.sense_cell hne

lemma readScale {s : Setup} (hs : s.span = r.span) (δ : ℤ → ℝ) (u : Ground (Ten ℝ)) :
    (r.scene s δ).readScale u = r.bias (r.listen u) := by
  funext n
  let f : Ground ℝ := fun t x => r.recv t x ⬝ᵥ u t x
  change sample s.span n f = _
  rw [hs, bias]
  split
  case isTrue hn => exact congrArg (sample r.span · f) hn
  case isFalse hn =>
    have hz (t : ℝ) (ht : t ∈ first r.span n) : (∫ x in cube, f t x) = 0 := by
      have hsense : r.sense t = 0 := not_not.mp fun he => hn (h.sense_first ht he)
      simp only [f, recv, hsense, zero_mul, zero_smul, zero_dotProduct, integral_zero]
    exact (setIntegral_congr_fun (show MeasurableSet (first r.span n) from measurableSet_Icc)
      (show EqOn (fun t => ∫ x in cube, f t x) (fun _ => 0) _ from fun t => hz t)).trans
      (integral_zero _ _)

end Valid
end Roll

end
end

end OAI.MathematicalPhysics.VacuumCollapse.SmoothBranching.Ha
