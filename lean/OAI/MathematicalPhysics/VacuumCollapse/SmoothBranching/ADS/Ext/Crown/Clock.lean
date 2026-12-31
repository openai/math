module

public import OAI.MathematicalPhysics.VacuumCollapse.SmoothBranching.ADS.Ext.Crown.Terrain
public import OAI.MathematicalPhysics.VacuumCollapse.SmoothBranching.ADS.Ext.RSiloCounterTally

/-!
# Bandwidth checks

Elementary bounds for palette bandwidths on the terrain.
-/

namespace OAI.MathematicalPhysics.VacuumCollapse.SmoothBranching.ADS.Ext.Crown

set_option autoImplicit false
set_option genSizeOf false
set_option genInjectivity false

@[expose] public section
noncomputable section

open Counter ZoomCalc

variable [Request] [Design] [Forecast]
variable {p : Plan}

namespace Plan.Leaf

theorem here (i : p.Leaf) (m : Mileage) : m.Here (i.year m) := by
  unfold year
  cases i.stand
  · exact m.ahead
  · exact m.now

theorem band_range {t : Toll} {y : Year} {u : ℝ}
    (i : p.Leaf) (h : t.Valid y u) :
    t.fee ≤ i.band t ∧ i.band t + t.fee ≤ t.wide := by
  unfold band
  cases i.stand
  · exact h.fast_range _
  · exact h.slow_range _

end Plan.Leaf

theorem Terrain.band [Zoom] {β ρ : Type} (e : Terrain p β ρ)
    {t : Toll} {y : Year} {u : ℝ} (h : t.Valid y u) (c : p.tune.Color) :
    0 ≤ (e.palette t c).band ∧ (e.palette t c).band ≤ t.wide := by
  cases c using p.colorCases with
  | pen i k =>
    rw [palette_pen]
    obtain ⟨hl, hu⟩ := i.band_range h
    exact ⟨h.fee_nonneg.trans hl, (le_add_of_nonneg_right h.fee_nonneg).trans hu⟩
  | guest j =>
    rw [palette_guest]
    exact ⟨h.guest_nonneg, (le_add_of_nonneg_right h.guest_nonneg).trans h.guest_bound⟩

end
end

end OAI.MathematicalPhysics.VacuumCollapse.SmoothBranching.ADS.Ext.Crown
