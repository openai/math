module

public import OAI.MathematicalPhysics.VacuumCollapse.StableAttractors.Ep.FourthExteriorGeometry
public import OAI.MathematicalPhysics.VacuumCollapse.StableAttractors.Ep.SecondFoundryDistrict
import OAI.MathematicalPhysics.VacuumCollapse.StableAttractors.Ep.FourthExteriorMarkers -- internal
import OAI.MathematicalPhysics.VacuumCollapse.StableAttractors.SecondFoundrySpecs -- internal
import OAI.MathematicalPhysics.VacuumCollapse.StableAttractors.Ep.EX.FourthExteriorGround

-- internal

/-! # Room through small end levels -/

namespace OAI.MathematicalPhysics.VacuumCollapse.StableAttractors.Ep

set_option autoImplicit false

open Cyl Filter

/-- Zone location controls for ray estimates. -/
public theorem zoneX_room : Usually (
    ∀ b : ℋ ℝ, Cv b 0 → Ev (∀ s : Side, ∀ x ∈ zoneX s 0.8 b,
      rad x ≤ 0.999 ∧
      (s = .inner → rad x ≤ 0.99 ∧ 0.1 * rimDelta ≤ radial x) ∧
      (s = .outer → -(design.δ/4) ≤ gap (station.H s) x))) := /-impl-/ by
  refine (markersX.and flatStation_roomy).mono ?_
  rintro _ ⟨mk, room⟩ b hb
  obtain ⟨C, hC, mp⟩ := mk.point
  have hδ := room.tube.buffer
  have tiny : Ev (b < 0.01) := hb.eventually (gt_mem_nhds (by norm_num))
  have e : Cv (widthX^8 + C * max b 0) 0 := by
    simpa only [zero_pow (by decide : 8 ≠ 0), max_self, mul_zero, add_zero] using
      (EX.width_cv.pow 8).add
        ((hb.max (tendsto_const_nhds (x := (0 : ℝ)))).const_mul C)
  have le : Ev (widthX^8 + C * max b 0 < design.δ/4) :=
    e.eventually (gt_mem_nhds (by positivity))
  evt [mp, tiny, le]
  rintro s x ⟨xt, xs, xp⟩
  cases s with
  | inner =>
    have r : rad x ≤ 0.99 := by
      by_contra! lt
      rw [(mp.post_overlap x ⟨by linarith only [lt], xt⟩).1] at xp
      linarith only [lt, xp, tiny]
    refine ⟨r.trans (by norm_num), fun _ => ⟨r, ?_⟩, by simp⟩
    rw [mp.start_annulus, le_div_iff₀ mp.delta_pos] at xs
    exact (mul_le_mul_of_nonneg_right (by norm_num) mp.delta_pos.le).trans xs
  | outer =>
    refine ⟨?_, by simp, fun _ => ?_⟩
    · by_contra! lt
      rw [mp.start_overlap x ⟨by linarith only [lt], xt⟩] at xs
      linarith only [lt, xs]
    · rw [neg_le]
      exact (mp.post_gap x xt).trans ((add_le_add le_rfl (mul_le_mul_of_nonneg_left
        (max_le_max xp le_rfl) (zero_le_one.trans hC))).trans le.le)

end OAI.MathematicalPhysics.VacuumCollapse.StableAttractors.Ep
