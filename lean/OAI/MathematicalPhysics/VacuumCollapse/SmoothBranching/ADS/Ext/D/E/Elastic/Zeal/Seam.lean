module

public import OAI.MathematicalPhysics.VacuumCollapse.SmoothBranching.ADS.Ext.D.E.Elastic.Zeal.Shuttle
public import OAI.MathematicalPhysics.VacuumCollapse.SmoothBranching.ADS.Ext.D.E.Engine.Kiln.Escrow
public import OAI.MathematicalPhysics.VacuumCollapse.SmoothBranching.ADS.Ext.D.E.EngineVoucherStub

/-!
# The compact-transmission problem

Here is what we attain for the actual-increment problem of
F.D8, as needed in the larger solve (F.D9–10), ADS
`dann`. One date of choking; any compact bill. Use compact
metric increments and new commands and their debts.

The payments are through arbitrary accuracy but modulo slack.
We also attain an **exact** missing-leg condition.

All this at real circumstances: e.g., we don't want the
payments just at zero background, nor do we want to even
make the missing-leg calculations at zero background.
-/

namespace OAI.MathematicalPhysics.VacuumCollapse.SmoothBranching.ADS.Ext.D.E.Elastic

set_option autoImplicit false
set_option genSizeOf false
set_option genInjectivity false

@[expose] public section
noncomputable section

open ZoomCalc Place Engine Engine.Kiln

variable [Request] [Design] [Forecast] [E.Size] [Place.Socket]

namespace Zeal

/-- Attain any price by compact payments. -/
def Solves [Zoom] {b : Book} (o : Office b) : Prop :=
  ∀ {j : ℕ}, 0 < j → j ≤ Rung.steps b.page →
    ∀ {u}, Satiety o j u →
    ∀ {f}, Bill o j f → Earns b j (b.pay j (Rung.order + 0.396)) f →
    ∀ q : ℝ, ∃ c esc g,
      Soft o j c ∧ Price (b.pay j (Rung.order + 0.391)) c ∧
      Cleared o j u esc ∧ Slack o j g ∧
      Price q (fx o j u c + gross o j u esc - f - g)

end Zeal

class Zeal [Charter] : Prop where
  zealous [Zoom] {i z o} : Office.Honest i z o → Zeal.Solves o

end
end

end OAI.MathematicalPhysics.VacuumCollapse.SmoothBranching.ADS.Ext.D.E.Elastic
