module

public import OAI.MathematicalPhysics.VacuumCollapse.BlackHoleFormation.Proof
public import Mathlib.MeasureTheory.Measure.Lebesgue.Basic

/-!
# The numerical interval in Paper VI

This corollary spells out the containment and length conditions in
“Critical scaling at cloaking”. The same parameters `k` give the
clock laws for both experiments and every prescribed fixed frame.
-/

namespace OAI.MathematicalPhysics.VacuumCollapse.BlackHoleFormation

set_option autoImplicit false

open SmoothBranching

open Set Filter MeasureTheory

/-- One positive constant works for all sufficiently large orders. -/
public theorem manuscriptClockBounds :
    ∃ c : ℝ, 0 < c ∧ ∀ᶠ j : ℕ in atTop,
      ∃ k : Law.Parameters,
        k.profile.lo < k.profile.hi ∧
        k.profile.band ⊆ Ioo (100 * (j : ℝ) - 152) (2000 * j) ∧
        c * j ≤ volume.real k.profile.band ∧
        ∀ G, NP.Alt.Sphere.Frame G → ∀ mode (q : ℕ) (T : SNews →L[ℝ] V q),
          ∃ F : Family, F.Valid j G mode T ∧ F.Laws mode k := by
  obtain ⟨c, hc, h⟩ := readingsTheorem
  refine ⟨c, hc, ?_⟩
  filter_upwards [h, eventually_gt_atTop (0 : ℕ)] with j hj hj₀
  obtain ⟨k, ⟨lower, upper, width⟩, laws⟩ := hj
  have hp : k.profile.lo < k.profile.hi :=
    sub_pos.mp ((mul_pos hc (Nat.cast_pos.mpr hj₀)).trans_le width)
  refine ⟨k, hp, ?_, ?_, laws⟩
  · intro x hx
    have left : 100 * (j : ℝ) - 152 < k.profile.lo :=
      (sub_lt_self _ (by norm_num : (0 : ℝ) < 152)).trans lower
    exact ⟨left.trans_le hx.1, hx.2.trans_lt upper⟩
  · rw [Law.Profile.band, Real.volume_real_Icc_of_le hp.le]
    exact width

end OAI.MathematicalPhysics.VacuumCollapse.BlackHoleFormation
