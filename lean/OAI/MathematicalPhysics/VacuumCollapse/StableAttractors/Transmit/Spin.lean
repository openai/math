module
public import OAI.MathematicalPhysics.VacuumCollapse.StableAttractors.ThirdTransmitOptic

/-!
# Optical target conventions

Positive null frames in the cylinder metric. The tilt ambiguity is not
prescribed. A prescribed rotation `R` means that ideally the frame
transported from the entrance agrees with the exit frame right-multiplied
by `spin R`, up to a further tilt.
-/

@[expose] public section
noncomputable section

namespace OAI.MathematicalPhysics.VacuumCollapse.StableAttractors.Transmit

set_option autoImplicit false

/-- A null rotation fixing the first vector of a null frame. -/
def tilt (b : X 2) : Mat 4 :=
  ![![1, -(b 0), -(b 1), -(b ⬝ᵥ b) / 2],
    ![0, 1, 0, b 0],
    ![0, 0, 1, b 1],
    ![0, 0, 0, 1]]

/-- A screen rotation. -/
def spin (R : Mat 2) : Mat 4 :=
  ![![1, 0, 0, 0],
    ![0, R 0 0, R 0 1, 0],
    ![0, R 1 0, R 1 1, 0],
    ![0, 0, 0, 1]]

end OAI.MathematicalPhysics.VacuumCollapse.StableAttractors.Transmit
