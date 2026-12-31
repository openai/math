module

public import OAI.MathematicalPhysics.VacuumCollapse.StableAttractors.CalcCv
import OAI.MathematicalPhysics.VacuumCollapse.StableAttractors.Scale.CalcBounds
import OAI.MathematicalPhysics.VacuumCollapse.StableAttractors.Ev

/-!
# Limits, intervals, small perturbations

A point on a segment with convergent endpoints converges to a point on
the limiting segment (along our ultrafilter). A nonzero limit gives an
ordinary Dom lower bound; a negative power bound gives convergence to zero.

See also `Calc.Log` (`Scale.Mag.of_tendsto`, `Scale.Bd.of_tendsto`).
-/

public section

namespace OAI.MathematicalPhysics.VacuumCollapse.StableAttractors

set_option autoImplicit false

open Filter Topology Set

theorem exists_cv_segment {E : Type*} [NormedAddCommGroup E] [NormedSpace ℝ E]
    {x y z : ℋ E} {a b : E} (hx : Cv x a) (hy : Cv y b)
    (hz : Ev (z ∈ segment ℝ x y)) : ∃ c ∈ segment ℝ a b, Cv z c := by
  simp only [segment_eq_image] at hz ⊢
  obtain ⟨t, ht, e⟩ := Ev.exists_and.mp hz
  obtain ⟨r, hr, h⟩ := exists_cv_mem isCompact_Icc ht
  exact ⟨_, ⟨r, hr, rfl⟩, Cv.congr_ev (((h.const_sub 1).smul hx).add (h.smul hy)) e⟩

theorem exists_cv_uIcc {x y z : ℋ ℝ} {a b : ℝ} (hx : Cv x a) (hy : Cv y b)
    (hz : Ev (z ∈ uIcc x y)) : ∃ c ∈ uIcc a b, Cv z c := by
  simp only [← segment_eq_uIcc] at hz ⊢
  exact exists_cv_segment hx hy hz

/-- Center by an integer number of periods and pass to a limit. -/
theorem exists_cv_mod (x : ℋ ℝ) {L : ℝ} (hL : 0 < L) :
    ∃ (k : ℋ ℤ) (t : ℝ), Cv (x - k * L) t := by
  have e : Ev (∃ k : ℤ, x - k * L ∈ Icc 0 (0+L)) := by
    refine Ev.all ?_
    intro
    obtain ⟨k, hk⟩ := (existsUnique_sub_zsmul_mem_Ico hL x 0).exists
    rw [zsmul_eq_mul] at hk
    exact ⟨k, hk.1, hk.2.le⟩
  obtain ⟨k, hk⟩ := Ev.exists_iff.mp e
  obtain ⟨t, _, ht⟩ := exists_cv_mem isCompact_Icc hk
  exact ⟨k, t, ht⟩

theorem exists_pos_cv_zero : ∃ ε : ℋ ℝ, Cv ε 0 ∧ Ev (0 < ε) := by
  obtain ⟨ε, h, hp⟩ := exists_follows
    (show ∃ᶠ y in 𝓝[>] (0 : ℝ), y ∈ Ioi 0 from eventually_mem_nhdsWithin.frequently)
  exact ⟨ε, h.mono_right nhdsWithin_le_nhds, hp⟩

theorem Cv.lower_dom {x : ℋ ℝ} {a : ℝ} (h : Cv x a) (ha : a ≠ 0) :
    ordinary.Dom (1 : ℋ ℝ) x := by
  have hi : Cv x⁻¹ a⁻¹ := h.inv₀ ha
  have hn : Ev (x ≠ 0) := h.ev (eventually_ne_nhds ha)
  simpa only [inv_one, inv_inv] using hi.dom.inv_real (hn.mono (inv_ne_zero ·))

variable {E : Type*} [SeminormedAddCommGroup E] {x y : ℋ E} {a : E}
  {K : Scale} {b : ℝ}

theorem Scale.Bd.cv_of_neg (h : K.Bd b x) (hb : b < 0) : Cv x 0 := by
  rw [Cv, Metric.tendsto_nhds]
  intro ε hε
  change Ev (dist x 0 < ε)
  simpa only [dist_zero_right, Real.norm_of_nonneg hε.le] using
    h.ev_lt (K.const_mag hε.ne').lo hb

theorem Cv.perturb_bd (hx : Cv x a) (h : K.Bd b (y - x)) (hb : b < 0) : Cv y a := by
  simpa only [sub_add_cancel, zero_add] using
    (show Cv ((y - x) + x) (0 + a) from (h.cv_of_neg hb).add hx)

end OAI.MathematicalPhysics.VacuumCollapse.StableAttractors
