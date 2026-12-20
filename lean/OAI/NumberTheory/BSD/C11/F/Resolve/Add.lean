module

public import OAI.NumberTheory.BSD.C11.F.Resolve.Basic
import OAI.NumberTheory.BSD.C11.F.Resolve.Localize

/-!
Additive calculus of slope resolutions.

If two degrees have resolutions with respect to a common label, their
sum is resolved with score the sum. Call upper bounds by a simple
localization: on event pieces one splits the strike using an
approximation to the second score.
-/

set_option autoImplicit false

public section

open MeasureTheory OAI.NumberTheory.HeckeWeil.AR

namespace OAI.NumberTheory.BSD.Degree

variable {L : Type*} [RankLat L] {α : Type*} [MeasurableSpace α]
  {D E F : Degree L} {x : Label L α} {f g : α → ℝ}

private lemma max_approx (a b t r : ℝ) :
    max (a - (t - r)) 0 + max (b - r) 0 ≤ max (a + b - t) 0 + |b - r| := by
  rcases le_total 0 (b - r) with h|h
  · rw [abs_of_nonneg h, max_eq_left h]
    exact add_le_add (max_le_max (by linarith only [h]) le_rfl) le_rfl
  · rw [abs_of_nonpos h, max_eq_right h, add_zero]
    exact max_le (by linarith only [le_max_left (a+b-t) 0])
      (add_nonneg (le_max_right ..) (neg_nonneg.mpr h))

namespace Resolved

/-- Add a score to an already resolved degree.

On events, degree is required to change exactly by the integral. On
arbitrary cuts within an event, the change minus any strike times length
is bounded above by the corresponding event call of the added score. -/
lemma add_bound (h : D.Resolved x f) (hg : Integrable g x.mass)
    (hr : ∀ u, F.reg u → D.reg u)
    (hre : ∀ s, MeasurableSet s → F.reg (x.ev s))
    (hd : ∀ s, MeasurableSet s → F.d (x.ev s) = D.d (x.ev s) + ∫ a in s, g a ∂x.mass)
    (hb : ∀ s, MeasurableSet s → ∀ u, F.reg u → u ≤ x.ev s → ∀ r,
      F.d u - D.d u - r * len u ≤ ∫ a in s, max (g a - r) 0 ∂x.mass) :
    F.Resolved x (fun a => f a + g a) := by
  have hi : Integrable (fun a => f a + g a) x.mass := h.integrable.add hg
  have hf : F.EventDensity x (fun a => f a + g a) := by
    refine .of_meas hi hre fun s hs => ?_
    rw [hd s hs, integral_add h.integrable.integrableOn hg.integrableOn, h.d_ev]
  refine hf.resolved fun t => ?_
  rw [← F.callOn_top, ← x.ev_univ, ← setIntegral_univ]
  refine (eventAdditive_call hf.splits t).localize_le_integral (integrableCall hi t)
    1 hg ?_ .univ
  intro s hs r
  refine F.callOn_le fun u hu hus => ?_
  have h₁ := D.le_callOn (hr u hu) hus (t - r)
  rw [h.callOn] at h₁
  have he : F.d u - t * len u =
      D.d u - (t - r) * len u + (F.d u - D.d u - r * len u) := by ring
  refine he.trans_le ((add_le_add h₁ (hb s hs u hu hus r)).trans ?_)
  have i₁ := integrableCall h.integrable (t - r)
  have i₂ := integrableCall hg r
  simp only [one_mul]
  rw [← integral_add i₁.integrableOn i₂.integrableOn]
  exact integral_mono (i₁.add i₂).integrableOn
    ((integrableCall hi t).add (hg.sub (integrable_const r)).abs).integrableOn
    (fun _ => max_approx ..)

lemma add' (h : D.Resolved x f) (k : E.Resolved x g)
    (hr : ∀ u, F.reg u ↔ D.reg u ∧ E.reg u)
    (hd : ∀ u, F.reg u → F.d u = D.d u + E.d u) :
    F.Resolved x (f + g) := by
  have hre s := (hr _).mpr ⟨h.reg s, k.reg s⟩
  apply h.add_bound k.integrable (fun u hu => ((hr u).mp hu).1) (fun s _ => hre s)
  · intro s _
    rw [hd _ (hre s), k.d_ev]
  · intro s _ u hu hus r
    rw [hd _ hu, add_sub_cancel_left, ← k.callOn]
    exact E.le_callOn ((hr u).mp hu).2 hus r

lemma add (h : D.Resolved x f) (k : E.Resolved x g)
    (e : ∀ u, F.extd u = D.extd u + E.extd u) :
    F.Resolved x (f + g) := by
  have hr u : F.reg u ↔ D.reg u ∧ E.reg u := by
    simp only [← extd_ne_bot, e, WithBot.add_ne_bot]
  refine h.add' k hr fun u hu => ?_
  rcases (hr u).mp hu with ⟨hd,he⟩
  rw [← WithBot.coe_eq_coe, WithBot.coe_add,
    ← D.extd_eq hd, ← E.extd_eq he, ← F.extd_eq hu, e]

end Resolved

lemma resolved_const (c : ℝ)
    (hr : ∀ s, D.reg (x.ev s))
    (hd : ∀ u, D.reg u → D.d u = c * len u) :
    D.Resolved x (fun _ => c) := by
  have h : D.EventDensity x (fun _ => c) := by
    refine ⟨integrable_const _, hr, ?_⟩
    intro s _
    rw [hd _ (hr s), setIntegral_const, x.len_ev, smul_eq_mul, mul_comm]
  refine h.resolved fun t => D.call_le fun u hu => ?_
  rw [hd _ hu, ← sub_mul, integral_const, smul_eq_mul,
      mul_comm _ (max _ _), ← x.len_ev, x.ev_univ]
  exact mul_le_mul (le_max_left ..) (len_le_total _) (len_nonneg _) (le_max_right ..)

lemma resolved_zero (x : Label L α) : (0 : Degree L).Resolved x 0 :=
  resolved_const 0 (fun _ => reg_zero _) (by simp)

lemma Resolved.shift (h : D.Resolved x f) (t : ℝ) :
    (D.shift t).Resolved x (fun a => f a + t) := by
  have k : ((0 : Degree L).shift t).Resolved x (fun _ => t) :=
    resolved_const t (by simp) (fun _ hu => by rw [d_shift 0 hu, d_zero, zero_add])
  refine h.add' k (by simp) fun u hu => ?_
  rw [d_shift D hu, d_shift _ (reg_zero u), d_zero, zero_add]

lemma Resolved.scale (h : D.Resolved x f) {c : ℝ} (hc : 0 ≤ c) :
    (D.scale c).Resolved x (fun a => c * f a) := by
  rcases hc.eq_or_lt with (rfl | hp)
  · simp only [zero_mul]
    exact resolved_const 0 h.reg (by simp [d_scale _ le_rfl])
  have hd : (D.scale c).EventDensity x (fun a => c * f a) := by
    refine ⟨h.integrable.const_mul c, h.reg, ?_⟩
    intro s _
    rw [d_scale _ hc, integral_const_mul, h.d_ev]
  refine hd.resolved fun t => (D.scale c).call_le fun u hu => ?_
  have k := mul_le_mul_of_nonneg_left (D.le_call hu (t/c)) hc
  rw [mul_sub, ← mul_assoc, mul_div_cancel₀ _ hp.ne', h.call, ← integral_const_mul] at k
  rw [d_scale _ hc]
  refine k.trans_eq (integral_congr_ae ?_)
  filter_upwards with a
  rw [mul_max_of_nonneg _ _ hc, mul_sub, mul_div_cancel₀ _ hp.ne', mul_zero]

end OAI.NumberTheory.BSD.Degree
