module

public import OAI.MathematicalPhysics.VacuumCollapse.SmoothBranching.ADS.Ext.J.Det.Tailor.TestInk
public import OAI.MathematicalPhysics.VacuumCollapse.SmoothBranching.ADS.Ext.J.Soft.Ribbon
public import OAI.MathematicalPhysics.VacuumCollapse.SmoothBranching.ADS.Ext.J.FieldAPI

/-!
# Dressing the unit tests

ADS jfabric. Temper provider: interface of `Temper`, gauge and
normalization argument in `Gauge` and `Ink`.
-/

namespace OAI.MathematicalPhysics.VacuumCollapse.SmoothBranching.ADS.Ext.J.Det

set_option autoImplicit false

public section

noncomputable section

section

open ZoomCalc Soft

variable [Request] [Design] [Forecast]

/-- Joint normalization by the gauge-fixed readouts. -/
@[expose, instance_reducible] def measured : Temper := ⟨Tailor.SizedHere⟩

attribute [local instance] measured

theorem measuredLaw [ArcTheory] [TransferTheory] [FilterTheory]
    [GenericTheory] [IntegrationTheory] [ElemTheory]
    [EE.Theory] [Cal.ZoomTheory] [PlaneTheory] [ProfileTheory]
    [Soft.Fourier] [Edge] [Pins] [Test] [ModeTheory] :
    @TemperLaw _ _ _ measured where
  resize hs hg e nz := by
    obtain ⟨_, hp⟩ := Soft.Fourier.ribbon.some_price e.pad.padded
    obtain ⟨_, hl⟩ := exists_low nz
    obtain ⟨_, hex⟩ := between hp hl
    refine Tailor.resize ?_ hg e hex
    have pv := hs.frame.plane
    have g := pv.geometry
    exact ⟨⟨hs, (ProfileTheory.rest g.valid).1, (ProfileTheory.plane pv).2.1⟩,
      e.tick, e.pure, And.left, Pins.tether hs e.tick e.pure,
      Edge.generic g.valid g.gaussian, Pad.pins _ _⟩
  size _ _ _ h := h.1
  exhibit _ _ _ h := h.2

end

scoped[OAI.MathematicalPhysics.VacuumCollapse.SmoothBranching.Assembly.Main] attribute [instance]
  SmoothBranching.ADS.Ext.J.Det.measured
  SmoothBranching.ADS.Ext.J.Det.measuredLaw

end
end

end OAI.MathematicalPhysics.VacuumCollapse.SmoothBranching.ADS.Ext.J.Det
