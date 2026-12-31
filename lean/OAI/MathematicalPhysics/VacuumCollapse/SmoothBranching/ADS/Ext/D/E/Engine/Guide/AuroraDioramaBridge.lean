module

public import OAI.MathematicalPhysics.VacuumCollapse.SmoothBranching.ADS.Ext.D.E.Engine.Aurora.DioramaBackdrop
public import OAI.MathematicalPhysics.VacuumCollapse.SmoothBranching.ADS.Ext.D.E.Engine.Guide

/-!
# Locating with a guide

Entry point to the locator, without the further EH design,
for a guide and its aperture geometry.
-/

namespace OAI.MathematicalPhysics.VacuumCollapse.SmoothBranching.ADS.Ext.D.E.Engine.Guide

set_option autoImplicit false

public section

open ZoomCalc Aurora Place Elastic Elastic.Symbol G.Head

variable [Request] [Design] [Forecast] [Touch.Battery]
    [FrameTheory] [Flute] [Boards] [Quill] [Wicket] [Ingot]
    [Zoom] {i : G.Issue} {z : Slip} {r : Oracle}
    {j : Jar (.openSet i.y i.h)} (g : Guide i z r j) (geo : j.Geometry)
include g geo

theorem parcel : j.Parcel := by
  obtain ⟨_, _, h⟩ := g.sprite
  exact ⟨g.ready, h.toVenue, h.view, h.toBells, h.tariff, h.receipt, geo⟩

theorem locator [Wire] : j.Locator := (g.parcel geo).locator

end

end OAI.MathematicalPhysics.VacuumCollapse.SmoothBranching.ADS.Ext.D.E.Engine.Guide
