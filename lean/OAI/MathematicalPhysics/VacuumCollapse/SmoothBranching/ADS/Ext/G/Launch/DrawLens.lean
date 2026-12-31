module

public import OAI.MathematicalPhysics.VacuumCollapse.SmoothBranching.ADS.Ext.G.Launch.Shade
public import OAI.MathematicalPhysics.VacuumCollapse.SmoothBranching.ADS.Wave.Pr.PayDraw

/-!
# The cuts and stage data from the draw

Reflecting proof. This is glue for working after the rounded solution
(ADS G-end).
-/

namespace OAI.MathematicalPhysics.VacuumCollapse.SmoothBranching.ADS.Ext.G.Launch

set_option autoImplicit false

@[expose] public section
noncomputable section

open ZoomCalc Wave Wave.Pr Screen

variable [Request] [Design] [Block] [Loom] [Tidy] [Draw] [Dress]

@[instance_reducible] def drawLens : Lens := ⟨Draw.Q Dress.z₀, Draw.cut⟩
@[instance_reducible] def drawShade : Shade := ⟨Draw.plan, Draw.splice, Draw.Q⟩

class DrawLens [Lens] [Shade] : Prop where
  tri : Lens.tri = Draw.Q Dress.z₀
  cut : Lens.cut = Draw.cut
  plan : Shade.plan = Draw.plan
  front : Shade.front = Draw.splice
  Q : Shade.Q = Draw.Q

attribute [local instance] drawLens drawShade in
theorem makeDrawLens : DrawLens :=
  ⟨rfl, rfl, rfl, rfl, rfl⟩

scoped[OAI.MathematicalPhysics.VacuumCollapse.SmoothBranching.Assembly.Main] attribute [instance] SmoothBranching.ADS.Ext.G.Launch.drawLens
scoped[OAI.MathematicalPhysics.VacuumCollapse.SmoothBranching.Assembly.Main] attribute [instance] SmoothBranching.ADS.Ext.G.Launch.drawShade
scoped[OAI.MathematicalPhysics.VacuumCollapse.SmoothBranching.Assembly.Main] attribute [instance] SmoothBranching.ADS.Ext.G.Launch.makeDrawLens

end
end

end OAI.MathematicalPhysics.VacuumCollapse.SmoothBranching.ADS.Ext.G.Launch
