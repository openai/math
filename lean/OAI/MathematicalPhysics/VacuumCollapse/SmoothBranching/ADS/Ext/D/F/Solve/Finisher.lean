module

public import OAI.MathematicalPhysics.VacuumCollapse.SmoothBranching.ADS.Ext.D.F.WaveDusk
public import OAI.MathematicalPhysics.VacuumCollapse.SmoothBranching.ADS.Ext.D.F.GliderGem

/-!
# Low solve at emission

Choosing the final layout and closing the returns through the
price needed for improvement. This is the stage of ADS demit
“Closing the return equations”, with the glider and Ward controls
also solved.
-/

namespace OAI.MathematicalPhysics.VacuumCollapse.SmoothBranching.ADS.Ext.D.F.Solve

set_option autoImplicit false

@[expose] public section

open Wave ZoomCalc

variable [Request] [Design] [Forecast] [Zoom] [J.Ray.Rule]

/-- Steering a licensed family of low sweep solvers. -/
class Finisher : Prop where
  solve {b : Pict.House} {u : Fan.Ash b.active} (L : Supply b) :
    License b u L → Glider.Prepared b.c →
      ∃ (f : Gateway) (q : Glider.Book f) (a : Rail f),
        Glider.Gem f ∧ f.Won ∧ Compatible b u f ∧ q.OK (op b f) ∧
          (L f q).Valid u q ∧ a.Funded ∧ (L f q).Earn a (42 * b.u)

end

end OAI.MathematicalPhysics.VacuumCollapse.SmoothBranching.ADS.Ext.D.F.Solve
