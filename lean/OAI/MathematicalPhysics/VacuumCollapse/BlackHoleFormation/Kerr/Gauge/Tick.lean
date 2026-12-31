module

public import Mathlib.Analysis.SpecialFunctions.SmoothTransition
import Mathlib.Analysis.Calculus.ContDiff.Deriv

/-!
# The exterior gauge calendar

On periods of length 32, driver and parameter updates occur a little
after the start, leaving delay and smooth overlap. Elementary calendar
functions.
-/

public section

namespace OAI.MathematicalPhysics.VacuumCollapse.BlackHoleFormation.Kerr.Gauge

set_option autoImplicit false
noncomputable section

open Filter
open scoped Topology ContDiff

@[expose] def tick (i : ℕ) : ℝ := 32 * i
@[expose] def current (t : ℝ) : ℕ := ⌊t / 32⌋₊

lemma tick_zero : tick 0 = 0 := by simp [tick]

lemma tick_add (i j : ℕ) : tick (i+j) = tick i + tick j := by
  simp only [tick, Nat.cast_add, mul_add]

lemma tick_succ (i : ℕ) : tick (i+1) = tick i + 32 := by
  rw [tick_add]
  simp [tick]

lemma tick_strictMono : StrictMono tick := fun _ _ h =>
  mul_lt_mul_of_pos_left (Nat.cast_lt.mpr h) (by norm_num)

lemma tick_mono : Monotone tick := tick_strictMono.monotone

lemma tick_nonneg (i : ℕ) : 0 ≤ tick i := tick_zero ▸ tick_mono (Nat.zero_le i)

lemma tick_current_le {t : ℝ} (h : 0 ≤ t) : tick (current t) ≤ t := by
  have : (current t : ℝ) ≤ t / 32 := Nat.floor_le (by positivity)
  exact (le_div_iff₀' (by norm_num : (0:ℝ)<32)).mp this

lemma lt_tick_current_succ (t : ℝ) : t < tick (current t) + 32 := by
  rw [← tick_succ]
  exact (div_lt_iff₀' (by norm_num : (0:ℝ)<32)).mp <|
    by simpa only [current, Nat.cast_add, Nat.cast_one] using Nat.lt_floor_add_one (t / 32)

/-- Smooth update ramp. -/
def ramp (u : ℝ) : ℝ := Real.smoothTransition (2*u - 5/2)
@[expose] def bump (u : ℝ) : ℝ := deriv ramp u

lemma ramp_cd : ContDiff ℝ ∞ ramp :=
  Real.smoothTransition.contDiff.comp ((contDiff_const.mul contDiff_id).sub contDiff_const)

lemma bump_cd : ContDiff ℝ ∞ bump := ContDiff.deriv' (by simpa using ramp_cd)

lemma ramp_ev_zero {u : ℝ} (h : u ≤ 1) : ramp =ᶠ[𝓝 u] fun _ => 0 :=
  (gt_mem_nhds (lt_of_le_of_lt h (by norm_num : (1:ℝ)<5/4))).mono fun _ h' =>
    Real.smoothTransition.zero_of_nonpos (by linarith only [h'])

lemma ramp_ev_one {u : ℝ} (h : 2 ≤ u) : ramp =ᶠ[𝓝 u] fun _ => 1 :=
  (lt_mem_nhds (lt_of_lt_of_le (by norm_num : (7/4:ℝ)<2) h)).mono fun _ h' =>
    Real.smoothTransition.one_of_one_le (by linarith only [h'])

lemma ramp_zero {u : ℝ} (h : u ≤ 1) : ramp u = 0 := (ramp_ev_zero h).eq_of_nhds

lemma ramp_one {u : ℝ} (h : 2 ≤ u) : ramp u = 1 := (ramp_ev_one h).eq_of_nhds

lemma bump_zero {u : ℝ} (h : u ≤ 1 ∨ 2 ≤ u) : bump u = 0 := by
  rcases h with h|h
  · exact (ramp_ev_zero h).deriv_eq.trans (deriv_const u _)
  · exact (ramp_ev_one h).deriv_eq.trans (deriv_const u _)

lemma ramp_hasDerivAt (u : ℝ) : HasDerivAt ramp (bump u) u :=
  (ramp_cd.differentiable (by simp) u).hasDerivAt

/-- To splice period-wise formulas at the tick times. -/
lemma splice {t : ℝ} {E : Type*} (F : ℕ → E)
    (overlap : ∀ j, tick j + 31 ≤ t → t ≤ tick j + 33 → F j = F (j+1))
    {i : ℕ} (lo : tick i - 1 ≤ t) (hi : t ≤ tick i + 33) :
    F (current t) = F i := by
  set j := current t
  have lj : tick j - 1 ≤ t := by
    rcases lt_or_ge t 0 with h|h
    · have : j = 0 := Nat.floor_of_nonpos (div_nonpos_of_nonpos_of_nonneg h.le (by norm_num))
      rw [this]; exact le_trans (sub_le_sub_right (tick_mono (Nat.zero_le i)) _) lo
    · exact (sub_le_self _ zero_le_one).trans (tick_current_le h)
  have uj : t ≤ tick j + 33 := (lt_tick_current_succ t).le.trans
    (by gcongr; norm_num)
  suffices ∀ k m, k < m → tick m - 1 ≤ t → t ≤ tick k + 33 → F k = F m by
    rcases lt_trichotomy j i with h|h|h
    · exact this j i h lo uj
    · rw [h]
    · exact (this i j h lj hi).symm
  intro k m h l u
  rcases (show k+1 ≤ m from h).eq_or_lt with rfl|h
  · exact overlap k (by rw [tick_succ] at l; linarith only [l]) u
  · have hh : tick (k+1+1) ≤ tick m := tick_mono h
    rw [tick_succ, tick_succ] at hh
    linarith only [hh,l,u]

end

end OAI.MathematicalPhysics.VacuumCollapse.BlackHoleFormation.Kerr.Gauge
