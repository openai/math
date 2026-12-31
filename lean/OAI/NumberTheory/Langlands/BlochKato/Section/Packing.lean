module

public import Mathlib.Topology.Instances.ENNReal.Lemmas

/-!
# Packing estimate and simultaneous limits
-/

@[expose] public section

noncomputable section

namespace OAI.NumberTheory.Langlands.BlochKato.Section

open Filter Topology
open scoped ENNReal
open ENNReal (ofReal)

/-- Superadditive on a shifted scale. -/
structure Packs (s : ℝ) (f : ℝ → ℝ≥0∞) : Prop where
  vanish {a} (ha : a ≤ s) : f a = 0
  add {a b} (ha : s ≤ a) (hb : s ≤ b) : f a + f b ≤ f (a + b - s)

/-- Best ratio. We give zero weight outside the range. -/
def peak (s : ℝ) (f : ℝ → ℝ≥0∞) :=
  ⨆ a, ofReal (1 / (a - s)) * f a

namespace Packs

variable {s : ℝ} {f : ℝ → ℝ≥0∞}

theorem inv_mul (c : ℝ) (hc : 0 < c) : ofReal (1 / c) * ofReal c = 1 := by
  rw [← ENNReal.ofReal_mul' hc.le, div_mul_cancel₀ _ hc.ne', ENNReal.ofReal_one]

theorem inv_zero (c : ℝ) (hc : c ≤ 0) : ofReal (1 / c) = 0 :=
  ENNReal.ofReal_of_nonpos (div_nonpos_of_nonneg_of_nonpos zero_le_one hc)

end Packs

/-- Induction with fixed positive step from a left tail. -/
theorem step_induction {P : ℝ → Prop} (s : ℝ) {c : ℝ} (hc : 0 < c)
    (base : ∀ a, a ≤ s → P a) (step : ∀ a, s < a → P (a - c) → P a) (a) : P a := by
  obtain ⟨n,hn⟩ := exists_nat_ge ((a - s) / c)
  rw [div_le_iff₀ hc] at hn
  induction n generalizing a with
  | zero => exact base a (by simpa using hn)
  | succ n ih =>
    rcases le_or_gt a s with h|h
    · exact base a h
    refine step a h (ih _ ?_)
    rw [Nat.cast_succ, add_mul, one_mul] at hn
    linarith

namespace Packs

variable {s : ℝ} {f : ℝ → ℝ≥0∞}

theorem lower (h : Packs s f) (a b) :
    ofReal (b - a) * (ofReal (1 / (a - s)) * f a) ≤ f b := by
  rcases le_or_gt a s with ha|ha
  · rw [inv_zero _ (sub_nonpos.mpr ha), zero_mul, mul_zero]
    exact zero_le
  induction b using step_induction a (sub_pos.mpr ha) with
  | base b hb =>
    rw [ENNReal.ofReal_of_nonpos (sub_nonpos.mpr hb), zero_mul]
    exact zero_le
  | step b hb ih =>
    rw [show b - a = (b - (a - s) - a) + (a - s) by ring]
    refine (mul_le_mul_left ENNReal.ofReal_add_le _).trans ?_
    rw [add_mul, mul_left_comm (ofReal (a - _)), ← mul_assoc (ofReal (1 / _)), inv_mul _ (by linarith)]
    rw [one_mul]
    refine ((add_le_add ih le_rfl).trans (h.add (by linarith) ha.le)).trans_eq ?_
    rw [show b - (a - s) + a - s = b by ring]

theorem upper (h : Packs s f) (a) :
    f a ≤ ofReal (a - s) * peak s f := by
  rcases le_or_gt a s with ha|ha
  · rw [h.vanish ha]; exact zero_le
  rw [peak, ENNReal.mul_iSup]
  refine le_iSup_of_le a ?_
  rw [← mul_assoc, mul_comm (ofReal (a - s)), inv_mul _ (by linarith), one_mul]

variable {ι : Type*} {l : Filter ι} {w : ι → ℝ}

theorem ratio_real (hw : Tendsto w l atTop) (a : ℝ) :
    Tendsto (fun i => 1 / w i * (w i - a)) l (𝓝 1) := by
  have h := (tendsto_const_nhds (x := (1 : ℝ))).sub
    ((tendsto_const_nhds (x := a)).div_atTop hw)
  rw [sub_zero] at h
  refine h.congr' ?_
  filter_upwards [hw.eventually (eventually_gt_atTop 0)] with i hi
  rw [mul_sub, div_mul_cancel₀ _ hi.ne']; ring

theorem ratio (hw : Tendsto w l atTop) (a : ℝ) :
    Tendsto (fun i => ofReal (1 / w i) * ofReal (w i - a)) l (𝓝 1) := by
  rw [← ENNReal.ofReal_one]
  refine (ENNReal.tendsto_ofReal (ratio_real hw a)).congr' ?_
  filter_upwards [hw.eventually (eventually_ge_atTop a)] with i hi
  exact ENNReal.ofReal_mul' (sub_nonneg.mpr hi)

theorem ratio_mul (hw : Tendsto w l atTop) (a : ℝ) {u : ι → ℝ≥0∞} {b}
    (hu : Tendsto u l (𝓝 b)) :
    Tendsto (fun i => ofReal (1 / w i) * (ofReal (w i - a) * u i)) l (𝓝 b) := by
  simp_rw [← mul_assoc]
  rw [← one_mul b]
  exact ENNReal.Tendsto.mul (ratio hw a) (.inl one_ne_zero) hu (.inr ENNReal.one_ne_top)

/-- Uniform diagonal limit. -/
theorem diagonal (hw : Tendsto w l atTop) {u : ι → ℝ → ℝ≥0∞}
    (hu : ∀ i, Packs s (u i)) (lim : ∀ a, Tendsto (fun i => u i a) l (𝓝 (f a)))
    {v : ι → ℝ≥0∞} (hv : Tendsto v l (𝓝 (peak s f)))
    (up : ∀ i, u i (w i) ≤ ofReal (w i - s) * v i) :
    Tendsto (fun i => ofReal (1 / w i) * u i (w i)) l (𝓝 (peak s f)) := by
  refine tendsto_order.2 ⟨?_, ?_⟩
  · intro b hb
    obtain ⟨a,ha⟩ := lt_iSup_iff.mp hb
    have t := ratio_mul hw a (ENNReal.Tendsto.const_mul (a := ofReal (1 / (a - s))) (lim a)
      (.inr ENNReal.ofReal_ne_top))
    filter_upwards [t.eventually_const_lt ha] with i hi
    exact hi.trans_le (mul_le_mul_right ((hu i).lower ..) _)
  · intro b hb
    filter_upwards [(ratio_mul hw s hv).eventually_lt_const hb] with i hi
    exact (mul_le_mul_right (up i) _).trans_lt hi

theorem tendsto (h : Packs s f) :
    Tendsto (fun a => ofReal (1 / a) * f a) atTop (𝓝 (peak s f)) :=
  diagonal tendsto_id (fun _ => h) (fun _ => tendsto_const_nhds)
    tendsto_const_nhds h.upper

theorem mul (h : Packs s f) (c) : Packs s (fun a => c * f a) where
  vanish ha := by rw [h.vanish ha, mul_zero]
  add ha hb := by rw [← mul_add]; exact mul_le_mul_right (h.add ha hb) c

end Packs

end OAI.NumberTheory.Langlands.BlochKato.Section
