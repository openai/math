module
public import OAI.MathematicalPhysics.VacuumCollapse.StableAttractors.ThirdTransmitPolygon
public import OAI.MathematicalPhysics.VacuumCollapse.StableAttractors.Ep.ThirdTransmitKnob
public import OAI.MathematicalPhysics.VacuumCollapse.StableAttractors.FifthBoard

import OAI.MathematicalPhysics.VacuumCollapse.StableAttractors.Transmit.Program

-- internal

/-!
# Preliminary wires and restoration

Downstream of seats. These choices include latent cell parameters, also
used (after final restoration) in `Ep.txWire` for tuning.
-/

public section
noncomputable section

namespace OAI.MathematicalPhysics.VacuumCollapse.StableAttractors.Ep

set_option autoImplicit false

open Transmit

/-- Ideal wire at epoch 0 (sending), before polygon perturbations. -/
def tempWire [Epoch] : ℋ (Port → Wire) := /-impl-/
  fun p => (template p).wire

/-- Ideal wire restored after a polygon perturbation. -/
def restore [Epoch] : ℋ (Port → Polygon → Seed → Wire) := /-impl-/
  fun p P u => ((template p).restored P u).wire

/-- Pole directions of restored wire as functions of two adjacent seeds. -/
def flex [Epoch] : ℋ (Port → Polygon → ℕ → Flex) := /-impl-/
  fun p => (template p).flex

end OAI.MathematicalPhysics.VacuumCollapse.StableAttractors.Ep
