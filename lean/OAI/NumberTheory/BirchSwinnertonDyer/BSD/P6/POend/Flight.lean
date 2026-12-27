module

public import OAI.NumberTheory.BirchSwinnertonDyer.BSD.P6.POend.Schedule
import Mathlib.Analysis.SpecialFunctions.Pow.Asymptotics
import Mathlib.Analysis.SpecificLimits.Basic

/-!
# The two scales

A window high in the upper half plane, at height c k^β. And a much
larger shift of wire digits used for seeing fine flag tests. In the
Calyx test the shift dominates exp(C k^β) in scale (so the number d
of shifted digits grows faster than k^β). Its exponent of growth b
must be small to limit the activation loss. In the marker test we use
height proportional to k to kill arc-extension errors and need only
a shift superpolynomial in scale. We can then use exponent b zero,
getting sharp bounds.
-/

@[expose] public noncomputable section

namespace OAI.NumberTheory.BirchSwinnertonDyer.BSD.P6.POend
open Asymptotics Filter Topology

structure Window where
  β : ℝ
  c : ℝ
  pos : 0 < β
  le : β ≤ 1
  cpos : 0 < c

namespace Schedule

variable (s : Schedule)

def height (w : Window) (n : ℕ) : ℝ := w.c * s.p w.β n

def Climbs (w : Window) (z : ℕ → ℂ) : Prop :=
  ∀ᶠ n in s.u, s.height w n ≤ (z n).im ∧ (z n).im ≤ 2 * s.height w n ∧ |(z n).re| ≤ 10

def center (w : Window) (n : ℕ) : ℂ := ⟨0,s.height w n⟩

lemma height_pos (w : Window) (n : ℕ) : 0 < s.height w n :=
  mul_pos w.cpos (s.p_pos ..)

lemma height_top (w : Window) : Tendsto (s.height w) s.u atTop :=
  (s.p_top w.pos).const_mul_atTop w.cpos

lemma climbs_center (w : Window) : s.Climbs w (s.center w) :=
  Eventually.of_forall fun n =>
    ⟨le_rfl, by change s.height w n ≤ _; linarith [s.height_pos w n], by norm_num [center]⟩

namespace Climbs

variable {s} {w : Window} {z z' : ℕ → ℂ}

lemma im_top (hz : s.Climbs w z) : Tendsto (fun n => (z n).im) s.u atTop :=
  tendsto_atTop_mono' _ (hz.mono fun _ h => h.1) (s.height_top w)

lemma sector (hz : s.Climbs w z) : ∀ᶠ n in s.u, |(z n).re| ≤ (z n).im := by
  filter_upwards [hz,hz.im_top.eventually (eventually_ge_atTop 10)] with n hn h
  exact hn.2.2.trans h

lemma norm (hz : s.Climbs w z) : ∀ᶠ n in s.u, ‖z n‖ ≤ 4 * s.height w n := by
  filter_upwards [hz,hz.sector] with n hn h
  have := Complex.norm_le_abs_re_add_abs_im (z n)
  rw [abs_of_nonneg ((s.height_pos w n).le.trans hn.1)] at this
  linarith [hn.2.1]

lemma grade (hz : s.Climbs w z) : s.Grade w.β z := by
  refine Grade.of_le (4 * w.c) ?_
  simpa only [mul_assoc,height] using hz.norm

lemma pair (hz : s.Climbs w z) (hz' : s.Climbs w z') :
    ∀ᶠ n in s.u, (z n).im / 2 ≤ (z' n).im ∧ ‖z' n - z n‖ ≤ 8 * (z n).im := by
  filter_upwards [hz,hz',hz.norm,hz'.norm] with n h h' hb hb'
  exact ⟨by linarith [h.2.1,h'.1],
    (norm_sub_le ..).trans (by linarith [h.1])⟩

end Climbs

/-- A packet of digit shifts and their logarithmic exponent of growth. -/
structure Shift where
  d : ℕ → ℕ
  b : ℝ
  nonneg : 0 ≤ b
  less : b < 1
  depth : Tendsto (fun n => Real.log (d n + 1) / Real.log (s.k n)) s.u (𝓝 b)

namespace Shift

variable {s}

def width (h : s.Shift) (n : ℕ) : ℝ := 2 ^ h.d n

lemma width_pos (h : s.Shift) (n : ℕ) : 0 < h.width n := pow_pos (by norm_num) _

def Foggy (h : s.Shift) : Prop :=
  s.Mist h.width (fun _ => (1:ℝ))

def Deep (h : s.Shift) (β : ℝ) : Prop :=
  ∀ C : ℝ, s.Mist h.width (fun n => Real.exp (C * s.p β n))

lemma Deep.foggy {h : s.Shift} {β} (hh : h.Deep β) : h.Foggy :=
  (hh 0).congr <| Eventually.of_forall fun _ => by simp

private lemma depth_sq {x : ℕ → ℝ} {β : ℝ}
    (hx : Tendsto x s.u atTop)
    (hl : Tendsto (fun n => Real.log (x n) / Real.log (s.k n)) s.u (𝓝 β)) :
    Tendsto (fun n => Real.log ((⌈x n ^ 2⌉₊ : ℝ) + 1) / Real.log (s.k n))
      s.u (𝓝 (2*β)) := by
  have h : Tendsto (fun n => Real.log (x n ^ 2) / Real.log (s.k n)) s.u (𝓝 (2*β)) := by
    simpa [Real.log_pow,mul_div_assoc] using hl.const_mul 2
  refine tendsto_of_tendsto_of_tendsto_of_le_of_le' h
    (by simpa only [add_zero] using h.add (s.log_k_top.const_div_atTop (Real.log 3))) ?_ ?_
  · filter_upwards [hx.eventually (eventually_gt_atTop 0)] with n hn
    exact div_le_div_of_nonneg_right
      (Real.log_le_log (by positivity)
        ((Nat.le_ceil _).trans (le_add_of_nonneg_right (by norm_num))))
      (s.log_k_pos _).le
  · filter_upwards [hx.eventually (eventually_gt_atTop 1)] with n hn
    have hpos : 0 < x n := by linarith
    rw [← add_div, ← Real.log_mul (by positivity) (by norm_num)]
    apply div_le_div_of_nonneg_right _ (s.log_k_pos _).le
    apply Real.log_le_log (by positivity)
    nlinarith [Nat.ceil_lt_add_one (sq_nonneg (x n))]

private lemma sq_shift {x : ℕ → ℝ} {β : ℝ}
    (hβ : 0 ≤ β) (hβ' : 2*β < 1)
    (hx : ∀ᶠ n in s.u, Real.log (s.k n) ≤ x n)
    (hl : Tendsto (fun n => Real.log (x n) / Real.log (s.k n)) s.u (𝓝 β)) :
    ∃ h : s.Shift, h.b = 2*β ∧
      ∀ C : ℝ, s.Mist h.width (fun n => Real.exp (C * x n)) := by
  have ht := tendsto_atTop_mono' _ hx s.log_k_top
  let h : s.Shift := ⟨fun n => ⌈x n ^ 2⌉₊, 2*β, by positivity, hβ', depth_sq ht hl⟩
  refine ⟨h,rfl,fun C q => IsBigO.of_norm_eventuallyLE ?_⟩
  have h2 : 0 < Real.log 2 := Real.log_pos (by norm_num)
  filter_upwards [hx,(ht.const_mul_atTop h2).eventually (eventually_ge_atTop (C+|q|))]
    with n hn hC
  rw [Real.norm_of_nonneg (Real.exp_pos _).le, ← Real.log_le_log_iff
    (Real.exp_pos _) (mul_pos (s.p_pos ..) (h.width_pos _)), Real.log_exp,
    Real.log_mul (s.p_pos ..).ne' (h.width_pos _).ne', log_p, width, Real.log_pow]
  have hq : -q * Real.log (s.k n) ≤ |q| * x n :=
    mul_le_mul (neg_le_abs q) hn (s.log_k_pos n).le (abs_nonneg _)
  have hd : x n ^ 2 ≤ (h.d n : ℝ) := Nat.le_ceil _
  linarith [mul_le_mul_of_nonneg_right hC ((s.log_k_pos n).le.trans hn),
    mul_le_mul_of_nonneg_right hd h2.le]

end Shift

lemma shift_marker : ∃ h : s.Shift, h.b = 0 ∧ h.Foggy := by
  have hl : Tendsto (fun n => Real.log (Real.log (s.k n)) / Real.log (s.k n)) s.u (𝓝 0) := by
    have := (isLittleO_log_rpow_atTop (by norm_num : (0:ℝ) < 1)).tendsto_div_nhds_zero
    simp only [Real.rpow_one] at this
    exact this.comp s.log_k_top
  obtain ⟨h,hb,hh⟩ := Shift.sq_shift le_rfl (by norm_num) (Eventually.of_forall fun _ => le_rfl) hl
  exact ⟨h,by simpa using hb,(hh 0).congr (Eventually.of_forall fun _ => by simp)⟩

lemma shift_calyx {β : ℝ} (hβ : 0 < β) (hβ' : 2*β < 1) :
    ∃ h : s.Shift, h.b = 2*β ∧ h.Deep β := by
  apply Shift.sq_shift hβ.le hβ'
  · have ht : Tendsto (fun n => Real.log (s.k n) / s.p β n) s.u (𝓝 0) :=
      (isLittleO_log_rpow_atTop hβ).tendsto_div_nhds_zero.comp s.k_top
    filter_upwards [ht.eventually (ge_mem_nhds (by norm_num : (0:ℝ) < 1))] with n hn
    exact (div_le_one (s.p_pos ..)).mp hn
  · refine tendsto_const_nhds.congr (fun n => ?_)
    rw [log_p, mul_div_cancel_right₀ _ (s.log_k_pos _).ne']

/-- Exponential scale with rate C in k. -/
def fine (C : ℝ) (n : ℕ) : ℝ := Real.exp (-C * s.k n)

lemma fine_pos (C : ℝ) (n) : 0 < s.fine C n := Real.exp_pos _

namespace Shift
variable {s}

def tiny (h : s.Shift) (C : ℝ) (n : ℕ) : ℝ :=
  h.width n * s.fine C n

lemma Foggy.fine {h : s.Shift} (hh : h.Foggy) (C : ℝ) :
    s.Mist (h.tiny C) (s.fine C) := by
  intro q
  apply ((hh q).mul (isBigO_refl (s.fine C) s.u)).congr
  · intro n; exact one_mul _
  · intro n; exact mul_assoc ..

lemma Foggy.grade {E : Type*} [SeminormedAddCommGroup E] {h : s.Shift}
    (hh : h.Foggy) {q} {x : ℕ → E} (hx : s.Grade q x) :
    s.Mist h.width x :=
  Mist.pair_le hh hx (Eventually.of_forall fun _ => by simp)

lemma Deep.height {h : s.Shift} {w : Window} {z}
    (hh : h.Deep w.β) (hz : s.Climbs w z) (a : ℝ) :
    s.Mist h.width (fun n => Real.exp (a * (z n).im)) := by
  refine (hh (|a| * 2 * w.c)).pull (IsBigO.of_norm_eventuallyLE ?_)
  filter_upwards [hz] with n hn
  rw [Real.norm_of_nonneg (Real.exp_pos _).le]
  apply Real.exp_le_exp.mpr
  rw [mul_assoc, mul_assoc]
  exact mul_le_mul (le_abs_self _) hn.2.1 ((s.height_pos _ _).le.trans hn.1) (abs_nonneg _)

lemma Foggy.error {h : s.Shift} {w : Window} {z} {a C : ℝ}
    (hh : h.Foggy) (hz : s.Climbs w z) (hw : w.β = 1) (ha : 0 ≤ a) (hc : C ≤ a * w.c) :
    s.Mist (h.tiny C) (fun n => Real.exp (-a * (z n).im)) := by
  refine (hh.fine C).pull (IsBigO.of_norm_eventuallyLE ?_)
  filter_upwards [hz] with n hn
  rw [Real.norm_of_nonneg (Real.exp_pos _).le]
  apply Real.exp_le_exp.mpr
  rw [neg_mul, neg_mul, neg_le_neg_iff]
  refine (mul_le_mul_of_nonneg_right hc (s.k_pos n).le).trans ?_
  rw [mul_assoc]
  exact mul_le_mul_of_nonneg_left (by simpa only [Schedule.height,hw,p_one] using hn.1) ha

end Shift

end Schedule
end OAI.NumberTheory.BirchSwinnertonDyer.BSD.P6.POend
