module

public import OAI.MathematicalPhysics.VacuumCollapse.SmoothBranching.ADS.Ext.D.E.Engine.Kiln.Ore.Wager
public import OAI.MathematicalPhysics.VacuumCollapse.SmoothBranching.ADS.Ext.D.E.Engine.Kiln.Ore.Night
public import OAI.MathematicalPhysics.VacuumCollapse.SmoothBranching.ADS.Ext.D.E.Engine.Kiln.OreShop
public import OAI.MathematicalPhysics.VacuumCollapse.SmoothBranching.ADS.Ext.D.E.EngineVoucherStub
public import OAI.MathematicalPhysics.VacuumCollapse.SmoothBranching.ADS.Ext.D.G.ShellStage

/-!
# The three local receipts

API for reading through *actual* coherent transactions. Compare F.D5,
D7–8 and D10.
-/

namespace OAI.MathematicalPhysics.VacuumCollapse.SmoothBranching.ADS.Ext.D.E.Engine.Kiln

set_option autoImplicit false
set_option genSizeOf false
set_option genInjectivity false

@[expose] public section
noncomputable section

open ZoomCalc Place Aurora G.Head

variable [Request] [Design] [Forecast] [E.Size] [Place.Socket] [Charter] [Flute]

class OreVein : Prop where
  mine [Zoom] {i z o} (h : Office.Honest i z o) (n)
      (pos : 0 < n.date.val)
      (kind : n.kind = .loom ∨ n.kind = .pair) : Ore.Mine o n
  night [Zoom] {i z o} (h : Office.Honest i z o) : Ore.Night o
  /-- `Shop` does not depend on the extra clock parameters. -/
  shop [Zoom] {i z o} (h : Office.Honest i z o) (e : G.EChi) : Ore.Shop o (i.alter e)

omit [Charter] in
theorem Ore.Shop.changeEChi [Zoom] {i : G.Issue} {o : Office (.openSet i.y i.h)}
    {e} (h : Shop o (i.alter e)) (e' : G.EChi) : Shop o (i.alter e') where
  rates := by
    intro c t k T z p hw hk hr hw' hs
    obtain ⟨h₁,h₂,h₃,h₄,h₅,h₆⟩ := h.rates hw hk hr hw' hs
    exact ⟨h₁,h₂,h₃,h₄,h₅,h₆⟩
  sale := h.sale

end
end

end OAI.MathematicalPhysics.VacuumCollapse.SmoothBranching.ADS.Ext.D.E.Engine.Kiln
