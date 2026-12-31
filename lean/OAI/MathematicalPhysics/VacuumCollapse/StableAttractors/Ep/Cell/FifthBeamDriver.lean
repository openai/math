module
public import OAI.MathematicalPhysics.VacuumCollapse.StableAttractors.Ep.FifthBeamBounds
public import OAI.MathematicalPhysics.VacuumCollapse.StableAttractors.Ep.FifthBeamCore
public import OAI.MathematicalPhysics.VacuumCollapse.StableAttractors.Ep.FifthPelInstall
import all OAI.MathematicalPhysics.VacuumCollapse.StableAttractors.Ep.FifthBeamCore -- internal
import OAI.MathematicalPhysics.VacuumCollapse.StableAttractors.Ep.Cell.FifthBeamPic

-- internal

/-!
# The driver equations

The W (low displacement) and S
(remainder via subtraction) operator formulas, together with
the equations given by `Solution` in CellAPI, are the full
system. The W/S formulas are exact on channel lows.
-/

namespace OAI.MathematicalPhysics.VacuumCollapse.StableAttractors.Ep.Cell

set_option autoImplicit false
noncomputable section
public section

open Fifth
variable [Epoch]

theorem solve_bound [Cur] (c : Cell) (f : LF) (u v : Feed) :
    (c.solve f u v .bound).low = c.elPi .W (c.solve f u v .driver).low := /-impl-/ by
  rw [solve, page_driver, page_bound]; rfl

theorem solve_rem [Cur] (c : Cell) (f : LF) (u v : Feed) :
    (c.solve f u v .rem).low =
      (c.solve f u v .driver).low - c.elPi .S (c.solve f u v .driver).low := /-impl-/ by
  rw [solve, page_driver, page_rem]; rfl

theorem run_bound [Cur] (c : Cell) (f : LF) (u : Feed) :
    (c.run f u .bound).low = c.elPi .W (c.run f u .driver).low :=
  c.solve_bound ..

theorem run_rem [Cur] (c : Cell) (f : LF) (u : Feed) :
    (c.run f u .rem).low =
      (c.run f u .driver).low - c.elPi .S (c.run f u .driver).low :=
  c.solve_rem ..

end
end

end OAI.MathematicalPhysics.VacuumCollapse.StableAttractors.Ep.Cell
