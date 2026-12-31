module

public import OAI.MathematicalPhysics.VacuumCollapse.SmoothBranching.ADS.Ext.Relay.Bridge.Leading

/-!
# Where to split the bridge

We use two splits for the bridge overlay, one for each of the two
arms of the wall. The latitudes are given by solving the meridian
coincidence equation to leading order in wall width. In that equation
we use the velocity near the middle of the wall aperture; this is
to keep the split latitudes off the wall edges where they cross the
bridge.
-/

namespace OAI.MathematicalPhysics.VacuumCollapse.SmoothBranching.ADS.Ext.Relay.Wall

set_option autoImplicit false

@[expose] public section
noncomputable section

open scoped TrigBox
open Set Bridge

def midpointVelocity (p : ℝ) : ℝ :=
  0.0001 - Real.sqrt p / 2

private theorem midRange {p : ℝ} (hp : p ∈ Icc 0 1e-12) :
    midpointVelocity p ∈ Icc 0.000099 0.000101 := by
  unfold midpointVelocity
  trigbox [hp]

private theorem getRoot {v a b : ℝ} (ha : -0.97 ≤ a) (hb : b ≤ 0.97) (hab : a ≤ b)
    (h : wallGap v a ≤ 0 ∧ 0 ≤ wallGap v b) :
    ∃ y ∈ Icc a b, wallGap v y = 0 :=
  intermediate_value_Icc hab (fun _ hy =>
    (wallGap_deriv _ (Icc_subset_Icc ha hb hy)).continuousAt.continuousWithinAt) h

private theorem split1 (p : ℝ) :
    ∃ y ∈ Icc 0.5667 0.567, p ∈ Icc 0 1e-12 → wallGap (midpointVelocity p) y = 0 := by
  by_cases hp : p ∈ Icc 0 1e-12
  · simp only [hp, true_implies]
    apply getRoot (by norm_num) (by norm_num) (by norm_num)
    unfold wallGap ridge lap
    trigbox [midRange hp]
  · exact ⟨_,left_mem_Icc.mpr (by norm_num), fun h => (hp h).elim⟩

/-- Split latitude for crossing on the positive-time arm. -/
@[no_expose] def y1 (p : ℝ) := (split1 p).choose

theorem y1_bounds (p : ℝ) : y1 p ∈ Icc 0.5667 0.567 :=
  (split1 p).choose_spec.1

theorem y1_gap {p : ℝ} (hp : p ∈ Icc 0 1e-12) :
    wallGap (midpointVelocity p) (y1 p) = 0 := (split1 p).choose_spec.2 hp

private theorem split2 (p : ℝ) :
    ∃ y ∈ Icc 0.5691 0.5694, p ∈ Icc 0 1e-12 → wallGap (-midpointVelocity p) y = 0 := by
  by_cases hp : p ∈ Icc 0 1e-12
  · simp only [hp, true_implies]
    apply getRoot (by norm_num) (by norm_num) (by norm_num)
    unfold wallGap ridge lap
    trigbox [midRange hp]
  · exact ⟨_,left_mem_Icc.mpr (by norm_num), fun h => (hp h).elim⟩

/-- Split latitude for crossing on the negative-time arm. -/
@[no_expose] def y2 (p : ℝ) := (split2 p).choose

theorem y2_bounds (p : ℝ) : y2 p ∈ Icc 0.5691 0.5694 :=
  (split2 p).choose_spec.1

theorem y2_gap {p : ℝ} (hp : p ∈ Icc 0 1e-12) :
    wallGap (-midpointVelocity p) (y2 p) = 0 := (split2 p).choose_spec.2 hp

end
end

end OAI.MathematicalPhysics.VacuumCollapse.SmoothBranching.ADS.Ext.Relay.Wall
