module

public import OAI.MathematicalPhysics.VacuumCollapse.SmoothBranching.PRS.House.Desk.BrickBoxed
public import OAI.MathematicalPhysics.VacuumCollapse.SmoothBranching.PRS.OutwardHouseBoilerBay
public import OAI.MathematicalPhysics.VacuumCollapse.SmoothBranching.PRS.Vacuum.GeoWard

/-!
# Preparing auxiliary stabilization

Main contract. The criterion `Square` can be an implementation detail:
what matters is we can achieve it in the presence of the nondegeneracy
shields, and it is robust at ordinary scale. So we can choose boxes
ahead of time, even when exact vacuum stations will only be specified later.
-/

namespace OAI.MathematicalPhysics.VacuumCollapse.SmoothBranching.PRS.House.Brick

set_option autoImplicit false

@[expose] public section

open Cyl Boiler Ultra
open Render (VField)

abbrev Rule := ℕ → Fabric → VField → Box → Prop

structure Contract (Square : Rule) : Prop where
  craft {k p : ℕ} {g : Fabric} {d : VField} {β : ℝ} :
    400000 ≤ k → BayL k p g d β → Vacuum.Shields g →
      ∃ (B : Box) (ε : ℝ), 0 < B.δ ∧ 0 < ε ∧ Square p g d B ∧
        ∀ {g' d'}, BayL k p g' d' β →
          cdGauge k (g' - g) ε → cdGauge k (d' - d) ε →
            Square p g' d' B
  box (D : Desk) (B : Hy Box) :
    D.RawOK → D.Stock → D.RawSolver → Std 1 B → Ev (Square D.p D.raw D.dRaw B) →
      D.Boxed B

class API : Prop where
  rule : ∃ S, Contract S

end

end OAI.MathematicalPhysics.VacuumCollapse.SmoothBranching.PRS.House.Brick
