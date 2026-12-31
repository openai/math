module

public import OAI.MathematicalPhysics.VacuumCollapse.SmoothBranching.ADS.Ext.D.E.Engine.AuroraTheory
public import OAI.MathematicalPhysics.VacuumCollapse.SmoothBranching.ADS.Ext.D.E.Engine.Aurora.DioramaArch
public import OAI.MathematicalPhysics.VacuumCollapse.SmoothBranching.ADS.Ext.D.E.Engine.AuroraWeaveTheory
public import OAI.MathematicalPhysics.VacuumCollapse.SmoothBranching.ADS.Ext.D.E.Engine.Aurora.PhysicsSeal
public import OAI.MathematicalPhysics.VacuumCollapse.SmoothBranching.ADS.Ext.D.E.Engine.AuroraPreludeLaw
public import OAI.MathematicalPhysics.VacuumCollapse.SmoothBranching.ADS.Ext.D.E.Engine.Aurora.Seed.Playback
public import OAI.MathematicalPhysics.VacuumCollapse.SmoothBranching.ADS.Ext.D.E.Engine.Guide.BandPreWick

/-!
# Assembly: EH design

Prelude gives the fee comparisons, Physics the optical estimates
(on anchors), and we use Wick's result on illumination. So we
can set the stage (see Arch); then Weave for the canvas properties
and Playback for the launch map complete the design.
-/

namespace OAI.MathematicalPhysics.VacuumCollapse.SmoothBranching.ADS.Ext.D.E.Engine

set_option autoImplicit false

public section

open ZoomCalc Place Aurora Elastic Elastic.Symbol G.Head

variable [Request] [Design] [Forecast] [Touch.Battery]
  [FrameTheory] [Flute] [Boards] [Quill] [Wicket] [Ingot] [Size] [Socket]

theorem auroraTheory [EntryTheory] [WeaveTheory] [ShowtimeTheory]
    [Wire] [Pane.Factory] [ArcTheory] [RailTheory] [Axis.Theory]
    [GenericTheory] [IntegrationTheory] [ElemTheory] [TransferTheory] [FilterTheory]
    [Geo.OrthoTheory] [Geo.MeridianTheory] [Geo.StaffTheory]
    [Geo.Camera] [Pen.Press] [Geo.Locate] [G.Heads]
    [G.Wx.SkyTheory] [G.Lyre.Theory] [G.Quay] [G.Calendar] [G.Shell]
    [FourierTheory] [RawTheory] [ClockTheory] [G.Fares] :
    AuroraTheory where
  aurora {_ i z r j} g := by
    have span : LitBand j := by
      intro p q h hp hq t u
      have s := g.wick.span (h := h) hp hq t
      exact ⟨s.1.mp u, fun st => (s.2 u st).mp⟩
    have shine : j.Fanfare → Polished j :=
      Physics.fresnel g g.dawn
    exact Aurora.success g g.geometry span g.prelude shine
      (fun d => WeaveTheory.weave g d) (fun cues clear => Seed.casts g cues clear)

scoped[OAI.MathematicalPhysics.VacuumCollapse.SmoothBranching.Assembly.Main] attribute [instance] SmoothBranching.ADS.Ext.D.E.Engine.auroraTheory

end

end OAI.MathematicalPhysics.VacuumCollapse.SmoothBranching.ADS.Ext.D.E.Engine
