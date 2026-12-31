module
public import OAI.MathematicalPhysics.VacuumCollapse.StableAttractors.Packet.ParcelExtra
public import OAI.MathematicalPhysics.VacuumCollapse.StableAttractors.Packet.BurstOp

/-!
# Packet operations in flight
-/

namespace OAI.MathematicalPhysics.VacuumCollapse.StableAttractors.Packet

set_option autoImplicit false
open scoped Accelerate FastAdditive

@[expose] public section
noncomputable section

open Set Filter Topology

open Ep (K H)

variable [Epoch]

/-- Plan for composing symbol actions on a packet. -/
def cpPlan : PS.Plan := ⟨K, 0.7 * Ep.p⟩

namespace Birth

/-- Spatial scaling factor. -/
def scale (b : Birth) (t : ℝ) (i : Fin 3) : ℝ :=
  b.d t ^ Wedge.wt Ep.rates i

/-- Time derivative of the log of the scale. -/
def slope (i : Fin 3) : ℝ :=
  Ep.rates.κ * Wedge.wt Ep.rates i

/-- Eulerian (in fixed aligned coordinates) partial derivative. -/
def pt {E : Type} [NormedAddCommGroup E] [NormedSpace ℝ E]
    (b : Birth) (i : Fin 4) (f : X 4 → E) : X 4 → E :=
  pd i (f ∘ b.uncom) ∘ b.com

end Birth

end
end

end OAI.MathematicalPhysics.VacuumCollapse.StableAttractors.Packet
