module
public import OAI.MathematicalPhysics.VacuumCollapse.StableAttractors.Quartic.Spin
import OAI.MathematicalPhysics.VacuumCollapse.StableAttractors.Quartic.Kernel

-- internal

/-!
# Weak device law (V K6)

Façade for the functional used both to express scattering and to design
pulses, hence intentionally small. The integral formula `law` is in
Quartic.Kernel. See Quartic.Scatter and Quartic.Gain for the theorems.
-/

namespace OAI.MathematicalPhysics.VacuumCollapse.StableAttractors.Quartic

set_option autoImplicit false
public section
noncomputable section

open ER

/-- Pairing of outgoing emission profile with a test `z`, for incident
amplitude `H` (incoming face r-times-amplitude, first Fourier coefficient,
in aligned coordinates) and incident phase variation `y`. Defined by
our version of the quartet integral. -/
def device (g : Ten ℝ) (H : X 3 → Ten ℂ) (y z : X 3 → ℝ) : ℝ := /-impl-/
  law g H y z

end
end

end OAI.MathematicalPhysics.VacuumCollapse.StableAttractors.Quartic
