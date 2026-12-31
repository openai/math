module
public import OAI.MathematicalPhysics.VacuumCollapse.StableAttractors.Wedge.Drum.DrumAPI
import OAI.MathematicalPhysics.VacuumCollapse.StableAttractors.CalcXLemmas

-- internal

/-!
# The open wedge excludes the axis
-/

namespace OAI.MathematicalPhysics.VacuumCollapse.StableAttractors.Wedge.Drum

set_option autoImplicit false
open Filter Set
open scoped Topology

public section

theorem interior_below {D : Drum} {p : X 4} {f : ℝ → X 2 → ℝ}
    (hp : p ∈ interior (D.below f)) (hr : ‖D.rel p‖ < D.patch) :
    D.v p < f (p 0) (D.θ p) := /-impl-/ by
  let q v := D.pt (p 0) v (D.θ p)
  have cont : Continuous q := by unfold q pt; fun_prop
  have lim : Tendsto q (𝓝 (D.v p)) (𝓝 p) := by
    simpa only [q, pt_proj] using cont.tendsto (D.v p)
  rw [← mem_Iio, ← interior_Iic, mem_interior_iff_mem_nhds]
  filter_upwards [lim (mem_interior_iff_mem_nhds.mp hp),
    lim (D.rel_reg.continuous.norm.continuousAt (gt_mem_nhds hr))] with v hv hr
  simpa only [q, mem_Iic, time_pt, v_pt, θ_pt] using hv.2 hr

theorem Sound.interior_punct_wedge {D : Drum} (h : D.Sound) :
    interior D.wedge ⊆ D.punct := /-impl-/ by
  intro p hp hn
  have e : p = D.axis (p 0) := by unfold Drum.axis; rw [← hn, X.cons_tail]
  rw [e] at hp
  simpa using interior_below hp (by simpa using h.patch_pos)

end

end OAI.MathematicalPhysics.VacuumCollapse.StableAttractors.Wedge.Drum
