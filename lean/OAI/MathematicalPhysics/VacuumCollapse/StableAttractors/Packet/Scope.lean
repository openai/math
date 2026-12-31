module
public import OAI.MathematicalPhysics.VacuumCollapse.StableAttractors.Packet.BranchDefs
import OAI.MathematicalPhysics.VacuumCollapse.StableAttractors.Packet.Back

-- internal

/-!
# Positive branch symbols

EPacket and Slice.3. Left symbols on phase space Z4 (spatial
frequency ξ, ordinary sign convention `exp(+i x·ξ)`), with semiclassical parameter h.
Set h = 1 for the ordinary calculus. All symbols are actual internal functions;
their identities modulo negligible hold for the stencil product. They are local
in geometry, also modulo negligible.

Order-one symbols quantize operators multiplied by h; in particular velocities
and generators are for h∂t. The back action is the change of physical branch data
with the sign to return from the new measurement convention to the old.

See `BranchDefs` (hypotheses), `BranchAPI` (main results).
-/

namespace OAI.MathematicalPhysics.VacuumCollapse.StableAttractors.Packet.Scope

set_option autoImplicit false

public section
noncomputable section

open ER PS
open scoped Matrix.Norms.Elementwise

/-- Velocity graph. -/
def vel (S : Scope) : ℋ (Glass → ℝ → Symbol IdS IdS) := /-impl-/
  (Frame.vel (S := S)).fn

/-- Branch coordinates from displacement. Principal coordinates `topB`. -/
def read (S : Scope) : ℋ (Glass → ℝ → Symbol BIndex IdS) := /-impl-/
  (Frame.reading (S := S)).fn

/-- Inverse of read. -/
def lift (S : Scope) : ℋ (Glass → ℝ → Symbol IdS BIndex) := /-impl-/
  (Frame.writing (S := S)).fn

/-- Generator on the three-block coordinates. -/
def gen (S : Scope) : ℋ (Glass → ℝ → Symbol BIndex BIndex) := /-impl-/
  (Frame.gen (S := S)).fn

/-- Back action on physical branch coordinates. -/
def back (S : Scope) : ℋ (Glass → Change → ℝ → Symbol (Fin 2) (Fin 2)) := /-impl-/
  Back.back S

end
end

end OAI.MathematicalPhysics.VacuumCollapse.StableAttractors.Packet.Scope
