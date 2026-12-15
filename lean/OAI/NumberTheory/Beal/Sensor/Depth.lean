module

public import OAI.NumberTheory.Beal.Sensor.Trajectory

import Mathlib.MeasureTheory.Integral.DominatedConvergence

/-!
# Signal depths converge on the designated piece

 The noise channels lead precisely to the
target windows in the limit. On exterior pieces the channels require no
signal depth.
-/

public section
noncomputable section

set_option autoImplicit false

namespace OAI.NumberTheory.Beal.Sensor.Trajectory

open MeasureTheory Set Profile Filter Topology

variable {N : ℕ} (z : Trajectory N)
  (γ : Fin (N+1) → ℝ) (σ : Fin N → ℝ) (lower : Bool) (j : Fin N)

private theorem div_bound {r : ℝ} (hb : z.B.lo ≤ r) (x : ℝ) : x / r ≤ |x| / z.B.lo :=
  div_le_div₀ (abs_nonneg _) (le_abs_self _) z.B.pos hb

private theorem cheap {r T d : ℝ} (hc : (z.curve γ T).Valid)
    (hp : (z.port d σ T).Valid) (hr : 0 < r) (hb : r ≤ z.B.lo) :
    (z.curve γ T).cap r ≤ (z.port d σ T).line j r :=
  (z.cap_zero γ hc hr hb).trans_le (hp.line_nonneg j hr)

theorem eventually_exterior {d : ℝ} (hd : z.off < d) :
    ∀ᶠ T in atTop, ∀ r, 0 < r → (z.curve γ T).cap r ≤ (z.port d σ T).line j r := by
  filter_upwards [z.eventually_curve γ, z.eventually_port hd.le σ,
    z.eventually_step (sub_pos.mpr hd)
      (z.top j.castSucc + |γ j.castSucc - σ j| / z.B.lo)]
    with T hc hp h r hr
  rcases le_total r z.B.lo with hb|hb
  · exact z.cheap γ σ j hc hp hr hb
  · refine ((z.curve γ T).cap_le_line r j.castSucc).trans ?_
    rw [← sub_nonpos, z.line_gap]
    exact sub_nonpos.mpr ((add_le_add le_rfl (z.div_bound hb _)).trans h)

/-- Depth on the designated piece. -/
abbrev sent (T : ℝ) : ℝ → ℝ := (z.port z.off σ T).depth (z.curve γ T) lower j

/-- Target depth there. -/
abbrev target : ℝ → ℝ :=
  (bandAt z.B j.val).lid 0 (z.top j.castSucc) (γ j.castSucc - σ j)

private theorem ae_sent_eq :
    ∀ᵐ r ∂logHaar, ∀ᶠ T in atTop, z.sent γ σ lower j T r = z.target γ σ j r := by
  filter_upwards [logHaar_ae_pos, ae_winner z.B N] with r hr he
  unfold sent target
  rcases he with he|⟨k,hk⟩
  · filter_upwards [z.eventually_curve γ, z.eventually_port le_rfl σ] with T hc hp
    rw [Port.depth_zero _ _ _ hc hr (z.cheap γ σ j hc hp hr he.le),
      Band.lid_of_notMem]
    exact fun hj => he.not_ge ((lo_base ..).trans hj.1)
  · filter_upwards [z.eventually_curve γ, z.eventually_cap γ hk, z.eventually_other γ σ hk]
      with T hc he ho
    by_cases e : j.castSucc = k
    · subst k
      have hb := hk.mem
      rw [region_cast] at hb
      rw [Band.lid_of_mem _ _ _ _ hb]
      show max 0 (_ - (z.port z.off σ T).line j r) = _
      rw [Port.channel_eq_cap _ _ _ _
          (fun k h => ho k (Fin.castSucc_injective _ |>.ne h)),
        he, z.line_gap, sub_self, zero_mul, sub_zero]
    · rw [Port.depth_zero _ _ _ hc hr (ho j e), Band.lid_of_notMem]
      intro hj
      exact e (region_unique (by rw [region_cast]; exact hj) hk.mem)

/-- Compact tail cutoff. -/
private theorem eventually_tail :
    ∀ᶠ T in atTop, ∀ r, z.B.lo ≤ r → 2 * (bandAt z.B j.val).hi ≤ r →
      (z.curve γ T).cap r ≤ (z.port z.off σ T).line j r := by
  filter_upwards [eventually_ge_atTop 0,
    z.eventually_step (show (0:ℝ) < 1/2 by norm_num)
      (z.top j.succ + |γ j.succ - σ j| / z.B.lo)]
    with T hT h r hb hr
  refine ((z.curve γ T).cap_le_line r j.succ).trans ?_
  rw [curve_line, port_line]
  have h' : z.top j.succ + γ j.succ / r - σ j / r ≤
      (lead z.B j.val r - lead z.B j.succ.val r) * (z.h*T) := by
    rw [add_sub_assoc, ← sub_div]
    refine ((add_le_add le_rfl (z.div_bound hb _)).trans h).trans ?_
    apply mul_le_mul_of_nonneg_right _ (mul_nonneg z.pos.le hT)
    rw [Fin.val_succ, ← neg_sub, lead_succ]
    have : (bandAt z.B j.val).hi / r ≤ 1 / 2 :=
      (div_le_iff₀ (z.B.pos.trans_le hb)).mpr (by linarith)
    linarith
  linarith

private theorem eventually_bounded :
    ∃ f : ℝ → ℝ, Window 0 f ∧ ∀ᶠ T in atTop,
      Radial 0 (z.sent γ σ lower j T) ∧
      ∀ r, 0 < r → z.sent γ σ lower j T r ≤ f r := by
  let K := z.top j.castSucc + |γ j.castSucc - σ j| / z.B.lo
  let s := Icc z.B.lo (2 * (bandAt z.B j.val).hi)
  have hs : IsBand s := isBand_Icc z.B.pos _
  refine ⟨_, hs.window_rise 0 K, ?_⟩
  filter_upwards [z.eventually_curve γ, z.eventually_port le_rfl σ, z.eventually_tail γ σ j]
    with T hc hp ht
  refine ⟨hp.radial_depth _ _ hc, fun r hr => ?_⟩
  by_cases h : r ∈ s
  · rw [rise_of_mem _ _ h]
    refine (Port.depth_le _ _ _ hc hr).trans <| max_le_max_left _ <|
      (sub_le_sub_right ((z.curve γ T).cap_le_line r j.castSucc) _).trans ?_
    rw [line_gap, sub_self, zero_mul, sub_zero]
    exact add_le_add le_rfl (z.div_bound h.1 _)
  · rw [rise_of_notMem _ _ h]
    refine le_of_eq (Port.depth_zero _ _ _ hc hr ?_)
    rcases le_total r z.B.lo with hb|hb
    · exact z.cheap γ σ j hc hp hr hb
    · exact ht r hb (le_of_not_ge (fun hr => h ⟨hb,hr⟩))

theorem eventually_window : ∀ᶠ T in atTop, Window 0 (z.sent γ σ lower j T) := by
  obtain ⟨f,hf,h⟩ := z.eventually_bounded γ σ lower j
  filter_upwards [h] with T hT
  exact hf.of_le hT.1.measurable (fun _ hr => hT.1.le hr) hT.2

theorem tends_sent :
    Tendsto (fun T => ∫ r, |z.sent γ σ lower j T r - z.target γ σ j r| ∂logHaar)
      atTop (𝓝 0) := by
  obtain ⟨f,hf,h⟩ := z.eventually_bounded γ σ lower j
  have ht : Window 0 (z.target γ σ j) := Band.window_lid ..
  rw [← integral_zero ℝ ℝ (μ := logHaar)]
  refine tendsto_integral_filter_of_dominated_convergence
    (fun r => max (f r) (z.target γ σ j r)) ?_ ?_ ?_ ?_
  · filter_upwards [h] with T hT
    exact (hT.1.measurable.sub ht.measurable).norm.aestronglyMeasurable
  · filter_upwards [h] with T hT
    filter_upwards [logHaar_ae_pos] with r hr
    rw [Real.norm_eq_abs, abs_abs, abs_sub_le_iff]
    exact ⟨(sub_le_self _ (ht.le hr)).trans ((hT.2 r hr).trans (le_max_left ..)),
      (sub_le_self _ (hT.1.le hr)).trans (le_max_right ..)⟩
  · simpa only [sub_zero] using (hf.sup ht).logIntegrable
  · filter_upwards [z.ae_sent_eq γ σ lower j] with r hr
    refine tendsto_const_nhds.congr' ?_
    filter_upwards [hr] with T hT
    rw [hT, sub_self, abs_zero]

end OAI.NumberTheory.Beal.Sensor.Trajectory
