module

public import OAI.MathematicalPhysics.VacuumCollapse.StableAttractors.Station.ThirdWedgeWinds
public import OAI.MathematicalPhysics.VacuumCollapse.StableAttractors.Wedge.Zoom.Decode
public import OAI.MathematicalPhysics.VacuumCollapse.StableAttractors.CalcCv
public import OAI.MathematicalPhysics.VacuumCollapse.StableAttractors.SecondTailHistory
public import OAI.MathematicalPhysics.VacuumCollapse.StableAttractors.ThirdWedgeForge
import OAI.MathematicalPhysics.VacuumCollapse.StableAttractors.Wedge.Zoom.Compact -- internal
import OAI.MathematicalPhysics.VacuumCollapse.StableAttractors.Station.Winds.ThirdWedgeWindFieldHigh -- internal
import OAI.MathematicalPhysics.VacuumCollapse.StableAttractors.ThirdWedgeCoordsAPI -- internal
import OAI.MathematicalPhysics.VacuumCollapse.StableAttractors.Wedge.CoordsCot -- internal
import OAI.MathematicalPhysics.VacuumCollapse.StableAttractors.CalcParts -- internal
import OAI.MathematicalPhysics.VacuumCollapse.StableAttractors.Station.Winds.ThirdWedgeWindField -- internal
import OAI.MathematicalPhysics.VacuumCollapse.StableAttractors.Ray.Flows -- internal
import OAI.MathematicalPhysics.VacuumCollapse.StableAttractors.GeoTensorPullAlgebra -- internal
import OAI.MathematicalPhysics.VacuumCollapse.StableAttractors.Wedge.ZoomAPI -- internal
public import OAI.MathematicalPhysics.VacuumCollapse.StableAttractors.Accelerate

/-!
# Smooth packet tail estimates ([V] H5)

High order decay on a clear tail in the aligned chart.
-/

namespace OAI.MathematicalPhysics.VacuumCollapse.StableAttractors.Station.Winds

set_option autoImplicit false

public section

noncomputable section

open Wedge Ray Cyl Set Filter Topology
open scoped Accelerate
open Wedge.Zoom.Compact -- internal

variable {c : Source.Config} {S : Station c} (h : S.Winds) {D : Drum}
include h

/-- Smooth tail estimates on patches. Assumes smooth aligned metric on
ray and the limiting label in the upper wedge off axis (reference 0).
Derivatives include query time. -/
theorem clear_tail (hn : S.Nest D)
    (hc : Tail.Clear ordinary S.v D (S.deckPlay D))
    (a : ℝ × Phase 3)
    (hb : S.zoom.align.Basin a.1 a.2)
    (hg : ∀ t ≤ a.1, CAt ⊤ S.zoom.metric (event t (flow S.zoom.metric 0 a.1 t a.2)))
    (hy : X.tail (S.zoom.align.aim (0, a)).1 ≠ 0)
    (hz : (S.zoom.align.aim (0, a)).1 0 < D.upper * rho S.v (X.tail (S.zoom.align.aim (0, a)).1)) :
    CAt ⊤ (fun b => S.zoom.align.aim (0, b)) a ∧
    ∀ (l : ℋ (ℝ × Phase 3)) (t : ℋ ℝ), Cv l a → Follows t atBot →
      ordinary.Sym ⊤ (fun x : ℝ × (ℝ × Phase 3) =>
          S.zoom.align.view x.1 (0, x.2) - S.zoom.align.aim (0, x.2))
        (t, l) 1 (depth S.v 0 t ^ (αs S.v 0 / 5)) := /-impl-/ by
  have hw := h.rates.weights
  have hκ : 0 < S.v.κ := h.rates.pos
  let β := 0.4 * αs S.v 0 * S.v.κ
  have ch : S.zoom.align.Charted :=
    ⟨fun _ _ => contDiffAt_id, fun _ _ => contDiffAt_id,
      fun _ => rfl, fun _ => rfl, fun _ => rfl⟩
  have seg (u) (hu : u ≤ a.1) :
      CAt ⊤ (fun b : ℝ × Phase 3 => S.zoom.align.sample 0 b.1 b.2 u) a := by
    have hf := (hb.flows _ hu).reg_of (k := ⊤)
      (fun t ht => (hg _ (by rw [uIcc_of_ge hu] at ht; exact ht.2)).lower le_top)
      (fun _ _ => contDiffAt_const)
    have read (q) : CAt ⊤ (S.zoom.align.read 0 u) q := by
      rw [← ch.cot_read]
      exact (chart_uncom focus S.v 0 (k := ⊤) (event u q)).cot_reg.right
    exact (read _).chain
      (hf.chain (x := a) (f := fun b => (b.1, u, b.2))
        (contDiffAt_fst.prodMk (contDiffAt_const.prodMk contDiffAt_snd)))
  have data : Ends S.zoom.align a ⊤ β := by
    refine ⟨ch, hb, seg, mul_pos (mul_pos (by norm_num) (hw 0).1) hκ, le_top, ?_⟩
    intro u q hu hq
    rw [show S.zoom.align.moving = S.zoom.moving by
      funext r
      simp only [Zoom.moving, Zoom.align, Zoom.metric, pullMetric_id]]
    have hd := limit_depth hκ hu
    refine ⟨(h.zoom_field hd hq hb.neg).1, ?_⟩
    simpa only [depth_rpow, sub_zero] using h.field_high hn hc hd hq hb.neg hy hz
  refine ⟨data.label, fun l t hl ht => ?_⟩
  simp only [depth_rpow, sub_zero]
  rw [show αs S.v 0 / 5 * S.v.κ = β / 2 by unfold β; ring]
  exact data.error hl ht

end
end

end OAI.MathematicalPhysics.VacuumCollapse.StableAttractors.Station.Winds
