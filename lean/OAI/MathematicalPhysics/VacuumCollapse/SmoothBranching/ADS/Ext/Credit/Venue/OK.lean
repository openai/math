module

public import OAI.MathematicalPhysics.VacuumCollapse.SmoothBranching.ADS.Ext.BYearPrice
public import OAI.MathematicalPhysics.VacuumCollapse.SmoothBranching.ADS.Ext.BCreditBoard
public import OAI.MathematicalPhysics.VacuumCollapse.SmoothBranching.ADS.Ext.Pen.BLinkCalibration
public import OAI.MathematicalPhysics.VacuumCollapse.SmoothBranching.ADS.Ext.Pen.BLinkBuilt

/-!
# Each active snapshot is part of a prepared optical family
-/

namespace OAI.MathematicalPhysics.VacuumCollapse.SmoothBranching.ADS.Ext.Credit.Venue.OK

set_option autoImplicit false

@[expose] public section
noncomputable section

open ZoomCalc Pen

variable [Request] [Design] [Forecast] [Zoom] [Press]

theorem snap_built {e : Venue} (h : e.OK) (w : e.Wings) (v : K) :
    (e.snap w.1 v).Built (e.y.key w.1) (e.gear w.1) := by
  let c : Year.Cell := w.1
  have H : Prepared (e.y.key c) (e.gear c) (e.mill c)
      (fun v : Unit → K => e.snap c (v ())) (fun v => e.mast c (v ())) := by
    have r := h.active w
    refine ⟨⟨r.quality, r.mast⟩, ⟨r.valid, ?_, ?_, ?_, rfl, rfl⟩, fun _ => rfl⟩
    · exact Print.build_fine _ (knobs := e.leaf.knob c)
        (fun i => ⟨r.leaflet.knob c i, r.leaflet.knob_pos c i⟩)
    · rfl
    · change e.y.charge ≤ e.y.pen c 0
      yearprice []
  exact H.built (fun _ => v)

end
end

end OAI.MathematicalPhysics.VacuumCollapse.SmoothBranching.ADS.Ext.Credit.Venue.OK
