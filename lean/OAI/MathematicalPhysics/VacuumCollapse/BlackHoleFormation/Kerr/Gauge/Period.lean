module

public import OAI.MathematicalPhysics.VacuumCollapse.BlackHoleFormation.Kerr.Gauge.Tick
import Mathlib.Analysis.Calculus.MeanValue

/-!
# Exterior parameter steps

Generic calendar-driven interpolator, and a simple lemma killing
ancient parameter sequences with negative feedback.
-/

public section

namespace OAI.MathematicalPhysics.VacuumCollapse.BlackHoleFormation.Kerr.Gauge

set_option autoImplicit false
noncomputable section

open Filter Set
open scoped Topology ContDiff

variable {E : Type*} [NormedAddCommGroup E] [NormedSpace ℝ E]

lemma ramp_update_deriv (T t : ℝ) (q m : E) :
    HasDerivAt (fun s => q + ramp (s-T) • m) (bump (t-T) • m) t := by
  have h : HasDerivAt (fun s => ramp (s-T)) (bump (t-T)) t := by
    simpa only [mul_one] using! (ramp_hasDerivAt (t-T)).comp t
      ((hasDerivAt_id' t).sub_const T)
  exact (h.smul_const m).const_add q

lemma step_eq {p : ℝ → E} {m : E} {T t : ℝ} (ht : T ≤ t)
    (h : ∀ s ∈ Icc T t, HasDerivAt p (bump (s-T) • m) s) :
    p t = p T + ramp (t-T) • m :=
  eq_of_has_deriv_right_eq
    (f' := fun s => bump (s-T) • m)
    (fun s hs => (h _ (mem_Icc_of_Ico hs)).hasDerivWithinAt)
    (fun s _ => (ramp_update_deriv T s (p T) m).hasDerivWithinAt)
    (fun s hs => (h _ hs).continuousAt.continuousWithinAt)
    (fun s _ => (ramp_update_deriv T s (p T) m).continuousAt.continuousWithinAt)
    (by rw [sub_self, ramp_zero zero_le_one, zero_smul, add_zero]) _ (right_mem_Icc.mpr ht)

@[expose] def IsTick (T : ℝ) : Prop := ∃ i : ℤ, T = 32 * i

lemma IsTick.prev {T : ℝ} (h : IsTick T) : IsTick (T - 32) := by
  obtain ⟨i, rfl⟩ := h
  refine ⟨i-1, ?_⟩
  rw [Int.cast_sub, Int.cast_one, mul_sub, mul_one]

lemma exists_tick (t : ℝ) : ∃ T, IsTick T ∧ t ∈ Icc T (T+32) := by
  refine ⟨32 * ⌊t / 32⌋, ⟨_, rfl⟩, ?_, ?_⟩
  · exact (le_div_iff₀' (by norm_num : (0:ℝ)<32)).mp (Int.floor_le _)
  · have h := (div_lt_iff₀' (by norm_num : (0:ℝ)<32)).mp (Int.lt_floor_add_one (t/32))
    rw [mul_add, mul_one] at h
    exact h.le

lemma ancient_zero {p : ℝ → E} {last : ℝ}
    (h : ∀ T, IsTick T → ∀ t < last, t ∈ Icc T (T+32) →
      HasDerivAt p (bump (t-T) • -p T) t)
    {t : ℝ} (ht : t < last) : p t = 0 := by
  have step (T s : ℝ) (hT : IsTick T) (hs : s < last) (hq : s ∈ Icc T (T+32)) :
      p s = p T + ramp (s-T) • -p T :=
    step_eq hq.1 fun u hu => h T hT u (hu.2.trans_lt hs) ⟨hu.1,hu.2.trans hq.2⟩
  obtain ⟨T,hT,hq⟩ := exists_tick t
  have hzero : p T = 0 := by
    rw [step (T-32) T hT.prev (hq.1.trans_lt ht)
      ⟨sub_le_self _ (by norm_num), (sub_add_cancel T 32).ge⟩,
      ramp_one (by linarith only), one_smul, add_neg_cancel]
  rw [step T t hT ht hq, hzero, neg_zero, smul_zero, add_zero]

/-- Samples of interpolation driven by a possibly nonlinear readout
`m`: at a tick, sees current time and parameter value. -/
def samples (p₀ : E) (m : ℝ → E → E) : ℕ → E
  | 0 => p₀
  | i+1 =>
    let p := samples p₀ m i
    p + m (tick i) p

def interpolate (p₀ : E) (m : ℝ → E → E) (t : ℝ) : E :=
  let i := current t
  let p := samples p₀ m i
  p + ramp (t-tick i) • m (tick i) p

variable (p₀ : E) (m : ℝ → E → E)

lemma interpolate_apply (i : ℕ) {t : ℝ} (ht : t ∈ Icc (tick i-1) (tick i+33)) :
    interpolate p₀ m t =
    samples p₀ m i + ramp (t-tick i) • m (tick i) (samples p₀ m i) := by
  refine splice (fun i =>
    samples p₀ m i + ramp (t-tick i) • m (tick i) (samples p₀ m i)) ?_ ht.1 ht.2
  intro j hl hu
  rw [ramp_one (by linarith only [hl]),
    ramp_zero (by rw [tick_succ]; linarith only [hu]), one_smul, zero_smul, add_zero,
    samples]

lemma interpolate_zero {t : ℝ} (ht : t ≤ 1) : interpolate p₀ m t = p₀ := by
  have hc : current t = 0 :=
    Nat.floor_eq_zero.mpr <| (div_lt_iff₀ (by norm_num : (0:ℝ)<32)).mpr
      (ht.trans_lt (by norm_num))
  simp only [interpolate, hc, tick_zero, samples, sub_zero, ramp_zero ht, zero_smul, add_zero]

lemma interpolate_tick (i : ℕ) : interpolate p₀ m (tick i) = samples p₀ m i := by
  rw [interpolate_apply p₀ m i
    ⟨sub_le_self _ zero_le_one, le_add_of_nonneg_right (by norm_num)⟩,
    sub_self, ramp_zero zero_le_one, zero_smul, add_zero]

lemma overlap_mem {T t : ℝ} (h : t ∈ Icc T (T+32)) :
    Icc (T-1) (T+33) ∈ 𝓝 t :=
  Icc_mem_nhds ((sub_lt_self _ one_pos).trans_le h.1)
    (h.2.trans_lt <| by gcongr; norm_num)

lemma period_current {t : ℝ} (ht : 0 ≤ t) : t ∈ Icc (tick (current t)) (tick (current t)+32) :=
  ⟨tick_current_le ht, (lt_tick_current_succ t).le⟩

lemma interpolate_ev (i : ℕ) {t : ℝ} (ht : t ∈ Icc (tick i) (tick i+32)) :
    interpolate p₀ m =ᶠ[𝓝 t] fun u =>
      interpolate p₀ m (tick i) + ramp (u-tick i) • m (tick i) (interpolate p₀ m (tick i)) := by
  rw [interpolate_tick]
  exact mem_of_superset (overlap_mem ht) fun _ hz => interpolate_apply p₀ m i hz

lemma interpolate_cd : ContDiff ℝ ∞ (interpolate p₀ m) := by
  apply contDiff_iff_contDiffAt.mpr
  intro t
  rcases le_or_gt 0 t with h|h
  · refine ContDiffAt.congr_of_eventuallyEq ?_
      (interpolate_ev p₀ m (current t) (period_current h))
    exact contDiffAt_const.add ((ramp_cd.contDiffAt.comp t
      (contDiffAt_id.sub contDiffAt_const)).smul contDiffAt_const)
  · exact (contDiffAt_const (c := p₀)).congr_of_eventuallyEq
      ((gt_mem_nhds (h.trans zero_lt_one)).mono fun _ h => interpolate_zero p₀ m h.le)

lemma interpolate_deriv (i : ℕ) {t : ℝ} (ht : t ∈ Icc (tick i) (tick i+32)) :
    deriv (interpolate p₀ m) t = bump (t-tick i) • m (tick i) (interpolate p₀ m (tick i)) := by
  rw [(interpolate_ev p₀ m i ht).deriv_eq,
    (ramp_update_deriv (tick i) t ..).deriv]

/-- Delay congruence even if the driver jumps. -/
lemma interpolate_congr (m' : ℝ → E → E) {t : ℝ} (ht : 0 ≤ t)
    (h : ∀ u, 0 ≤ u → u ≤ t - 1/2 → m u = m' u) :
    interpolate p₀ m =ᶠ[𝓝 t] interpolate p₀ m' := by
  have sam (i : ℕ) (hi : tick i ≤ t) : samples p₀ m i = samples p₀ m' i := by
    induction i with
    | zero => simp only [samples]
    | succ i ih =>
      rw [tick_succ] at hi
      have h1 : tick i ≤ t - 1/2 := by linarith only [hi]
      rw [samples, samples, ih (by linarith only [hi]), h _ (tick_nonneg i) h1]
  let i := current t
  have ht' : t ∈ Icc (tick i) (tick i+32) := period_current ht
  refine (interpolate_ev p₀ m i ht').trans
    (EventuallyEq.trans ?_ (interpolate_ev p₀ m' i ht').symm)
  rw [interpolate_tick, interpolate_tick, sam i ht'.1]
  rcases le_or_gt (tick i) (t - 1/2) with h'|h'
  · rw [h _ (tick_nonneg i) h']
  · refine (gt_mem_nhds (by linarith only [h'] : t < tick i+1)).mono ?_
    intro s hs
    dsimp only
    rw [ramp_zero (by linarith only [hs]), zero_smul, zero_smul]

end

end OAI.MathematicalPhysics.VacuumCollapse.BlackHoleFormation.Kerr.Gauge
