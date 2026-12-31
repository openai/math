module
public import OAI.MathematicalPhysics.VacuumCollapse.StableAttractors.Fifth.SenseSpots
public import OAI.MathematicalPhysics.VacuumCollapse.StableAttractors.Ep.ThirdTunePrism
public import Mathlib.Analysis.Complex.Basic

/-!
# Sample pairs

Combined samples for both planning tasks.
-/

@[expose] public section
noncomputable section

namespace OAI.MathematicalPhysics.VacuumCollapse.StableAttractors

set_option autoImplicit false

namespace Fifth.Sense

/-- Current and previous launch samples. -/
abbrev Pack [Epoch] := Bool → Probe → Bool → ℂ

end Fifth.Sense
namespace Ep
open Fifth

/-- Pair up samples for launch epoch i using arrival-indexed data. -/
def samplePair [Epoch] [Cur] (x : ℤ → Probe → Bool → ℂ) (i : ℤ) : Sense.Pack
  | false => x (i + probeLag)
  | true => x (i - 1 + probeLag)

end Ep

end OAI.MathematicalPhysics.VacuumCollapse.StableAttractors
