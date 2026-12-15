module

public import OAI.NumberTheory.Beal.Cone.Geometry

public section
noncomputable section

namespace OAI.NumberTheory.Beal.ProbeCalculus.SectorTap

open Cone MeasureTheory

variable {I J : Sector} {H s D : ℝ}

private theorem width_le_add
    {p : Plane} (hH : 0 ≤ H) (Q : Sector)
    (h : ∀ r ∈ I, r ∉ J → 0 < temp r p → r ∈ Q ∧ temp r p ≤ H) :
    I.width (fun r => max (temp r p) 0)
      ≤ J.width (fun r => max (temp r p) 0) + Q.mass * H := by
  let f (r : ℝ) := max (temp r p) 0
  have hf (r) : 0 ≤ f r := le_max_right ..
  have hi : Integrable f slopeVol := (integrable_temp p).sup (integrable_const _)
  change I.width f ≤ J.width f + _
  rw [← Q.width_const]
  unfold Sector.width
  rw [← integral_indicator I.measurableSet, ← integral_indicator J.measurableSet,
    ← integral_indicator Q.measurableSet]
  rw [← integral_add (hi.indicator J.measurableSet)
    ((integrable_const _).indicator Q.measurableSet)]
  refine integral_mono (hi.indicator I.measurableSet)
    ((hi.indicator J.measurableSet).add ((integrable_const _).indicator Q.measurableSet)) ?_
  intro r
  have hj : 0 ≤ (J : Set ℝ).indicator f r := Set.indicator_nonneg (fun _ _ => hf _) _
  have hq : 0 ≤ (Q : Set ℝ).indicator (fun _ => H) r := Set.indicator_nonneg (fun _ _ => hH) _
  dsimp only
  by_cases hr : r ∈ (I : Set ℝ)
  · rw [Set.indicator_of_mem hr]
    by_cases hrj : r ∈ (J : Set ℝ)
    · rw [Set.indicator_of_mem hrj]
      exact le_add_of_nonneg_right hq
    · rcases le_or_gt (temp r p) 0 with hn | hp
      · exact (max_le hn le_rfl).trans (add_nonneg hj hq)
      · obtain ⟨hrq, ht⟩ := h r hr hrj hp
        rw [Set.indicator_of_mem (SetLike.mem_coe.mpr hrq)]
        exact (max_le ht hH).trans (le_add_of_nonneg_left hj)
  · rw [Set.indicator_of_notMem hr]
    exact add_nonneg hj hq

private theorem base_line (hle : J ≤ I) (hside : J.lo = I.lo ∨ J.hi = I.hi)
    (hD : I.hi - I.lo ≤ D) {w : ℝ} (hw : 0 < w) :
    ∃ (a : Plane) (Q : Sector), Q.hi - Q.lo = w ∧
      (∀ r ∈ J, 0 ≤ temp r a) ∧ (∀ r ∈ I, temp r a ≤ D) ∧
      (∀ r ∈ I, r ∉ J → -w < temp r a → r ∈ Q ∧ temp r a ≤ 0) := by
  obtain ⟨hl, hh⟩ := Sector.le_iff.mp hle
  rcases hside with h | h
  · refine ⟨!₂[-1, J.hi], ⟨J.hi, J.hi + w, by linarith⟩, by dsimp; ring, ?_, ?_, ?_⟩
    all_goals simp [Sector.mem_iff, temp]
    all_goals grind
  · refine ⟨!₂[1, -J.lo], ⟨J.lo - w, J.lo, by linarith⟩, by dsimp; ring, ?_, ?_, ?_⟩
    all_goals simp [Sector.mem_iff, temp]
    all_goals grind

theorem exists_site (hle : J ≤ I) (hside : J.lo = I.lo ∨ J.hi = I.hi)
    (hD : I.hi - I.lo ≤ D) (hH : 0 ≤ H) (hs : 0 < s) :
    ∃ p : Plane, (∀ r ∈ J, H ≤ temp r p) ∧
      I.width (fun r => max (temp r p) 0) ≤ H * (1 + s*D) ∧
      I.width (fun r => max (temp r p) 0) ≤
        J.width (fun r => max (temp r p) 0) + H * s⁻¹ := by
  obtain ⟨a, Q, hw, hj, hi, hq⟩ := base_line hle hside hD (inv_pos.mpr hs)
  have : 0 < D := lt_of_lt_of_le (sub_pos.mpr I.lt) hD
  let p := H • (up 1 + s • a)
  have hp (r) : temp r p = H * (1 + s * temp r a) := by simp only [p, temp_smul, temp_add, temp_up]
  refine ⟨p, ?_, ?_, ?_⟩
  · intro r hr
    rw [hp]
    exact le_mul_of_one_le_right hH
      (le_add_of_nonneg_right (mul_nonneg hs.le (hj r hr)))
  · calc
      _ ≤ I.width (fun _ => H * (1 + s*D)) := by
        refine I.width_mono (fun r hr => max_le ?_ (by positivity))
        rw [hp]
        gcongr
        exact hi r hr
      _ ≤ _ := by
        rw [I.width_const]
        exact mul_le_of_le_one_left (by positivity) I.mass_le_one
  · refine (width_le_add hH Q ?_).trans (add_le_add le_rfl ?_)
    · intro r hr hn
      rw [hp]
      intro h
      have ht := pos_of_mul_pos_right h hH
      have : -s⁻¹ < temp r a := by
        apply lt_of_mul_lt_mul_left _ hs.le
        rw [mul_neg, mul_inv_cancel₀ hs.ne']
        linarith
      obtain ⟨hrq, hre⟩ := hq r hr hn this
      exact ⟨hrq, mul_le_of_le_one_right hH (by simpa using
        (mul_nonpos_of_nonneg_of_nonpos hs.le hre))⟩
    · rw [mul_comm Q.mass]
      exact mul_le_mul_of_nonneg_left (Q.mass_le_sub.trans hw.le) hH

end OAI.NumberTheory.Beal.ProbeCalculus.SectorTap
