module
public import OAI.MathematicalPhysics.VacuumCollapse.StableAttractors.Ep.FifthClocks
public import OAI.MathematicalPhysics.VacuumCollapse.StableAttractors.FifthPieces
public import OAI.MathematicalPhysics.VacuumCollapse.StableAttractors.CalcX
import OAI.MathematicalPhysics.VacuumCollapse.StableAttractors.Ep.ThirdTunePrint -- internal
import OAI.MathematicalPhysics.VacuumCollapse.StableAttractors.ThirdLensGateClock

-- internal

/-!
# Vertex locations

After tuning and print site choice; before solving.
-/

namespace OAI.MathematicalPhysics.VacuumCollapse.StableAttractors.Ep

set_option autoImplicit false
public section
noncomputable section

/-- Eulerian coordinates of vertex at an epoch. -/
def event [Epoch] : ℋ (Vertex → ℤ → X 4) := /-impl-/
  fun
    | .gate g, i => (sillAt g i).x
    | .print b, i => fromPrint b 0 0 + X.cons (mark i) 0

/-- Vertex time. -/
def vertexTime [Epoch] : ℋ (Vertex → ℤ → ℝ) := /-impl-/
  fun v i => event v i 0

/-- Local clock near vertex for defining cuts. -/
def vertexClock [Epoch] : ℋ (Vertex → ℤ → X 4 → ℝ) := /-impl-/
  fun
    | .gate g, i => (sillAt g i).clock
    | .print _, _ => fun x => x 0

end
end

end OAI.MathematicalPhysics.VacuumCollapse.StableAttractors.Ep
