module

public import OAI.MathematicalPhysics.VacuumCollapse.SmoothBranching.ADS.Ext.G.MetreDefinitions

/-!
# From spark to output checkpoint

Foundry contract, AdS chapter G. Given a spark (an effective starting
solution), activate this day's groups, and peel a checkpoint with
small fee relative to the next day's prices. The close-to budget for
the pencil slot uses closeness of today's pencil to yesterday's.
-/

namespace OAI.MathematicalPhysics.VacuumCollapse.SmoothBranching.ADS.Ext.G.Foundry

set_option autoImplicit false

@[expose] public section

open ZoomCalc

variable [Request] [Design] [Block] [Foundry]

class Peel : Prop where
  peel : DayEstablished model fun d =>
    d.Ignites →
    d.pencil.Near d.seed.pen (0.27 * d.k / HG) →
    ∃ s : Seed K, s.CloseTo d.seed (d.k / (5 * HG)) ∧
      ∃ w, Check.Output s (d.e+d.slide) w d.soon HG d.height

end

end OAI.MathematicalPhysics.VacuumCollapse.SmoothBranching.ADS.Ext.G.Foundry
