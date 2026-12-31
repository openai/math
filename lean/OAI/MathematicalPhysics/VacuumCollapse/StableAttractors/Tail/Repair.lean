module

public import OAI.MathematicalPhysics.VacuumCollapse.StableAttractors.Tail.Frame
public import OAI.MathematicalPhysics.VacuumCollapse.StableAttractors.SobRCKDefs
import OAI.MathematicalPhysics.VacuumCollapse.StableAttractors.SobRCK

-- internal

/-!
# Repair and extension from wedge

To obtain ambient regularity and preserve periodicity we use a canonical
retarded extension (for domains having past-directed inward
cones). This also supplies canonical witnesses for WSmooth: extend the
core restriction, not seeing the tail. For a WSmooth field whose axis
values are meaningless, first fill them in from below. See `RepairAPI` for
properties.
-/

namespace OAI.MathematicalPhysics.VacuumCollapse.StableAttractors.Tail

set_option autoImplicit false

public section
noncomputable section

open Wedge Filter Set Topology

@[expose] def dirs : Set (X 4) := {v | v 0 ≤ 0}

@[expose] def aperture (d : Set (X 4)) := sSup {a | CKCones d dirs a a} / 2

/-- Retarded extension from a closed domain. -/
def extend {E : Type} [NormedAddCommGroup E] [NormedSpace ℝ E] [CompleteSpace E]
    (d : Set (X 4)) (f : X 4 → E) : X 4 → E := /-impl-/
  ckExtend d dirs (aperture d) (aperture d) f

@[expose] section

variable {E : Type} [NormedAddCommGroup E] [NormedSpace ℝ E] [CompleteSpace E]

open Classical in
/-- Replace the (unreliable) axis values by limits from below. -/
def mend (D : Drum) (f : X 4 → E) : X 4 → E :=
  fun x => if x ∈ D.punct then f x
    else limUnder (𝓝[<] (0 : ℝ)) fun v => f (D.pt (x 0) v 0)

/-- Fill in axis values and repair off-wedge values. -/
def repair (D : Drum) (f : X 4 → E) := extend D.wedge (mend D f)

/-- Canonical smooth part of a WSmooth field. -/
def regPart (D : Drum) (f : X 4 → E) := extend D.core (mend D f)

end

end
end

end OAI.MathematicalPhysics.VacuumCollapse.StableAttractors.Tail
