module

public import OAI.MathematicalPhysics.VacuumCollapse.StableAttractors.FifthCircuitSyntax
public import OAI.MathematicalPhysics.VacuumCollapse.StableAttractors.Fifth.SenseProbe
import OAI.MathematicalPhysics.VacuumCollapse.StableAttractors.FifthBusPulse

-- internal

/-!
# Detector addresses

The address earmarked for the gate of each probe. Static layout analysis
verifies the detector gates in this package are exactly there
(`bus_marks`).
-/

public section
noncomputable section

namespace OAI.MathematicalPhysics.VacuumCollapse.StableAttractors.Ep

set_option autoImplicit false

variable [Epoch]

/-- Board gate address of the specified detector. -/
def detAddr : Fifth.Probe → Addr := /-impl-/
  fun p => Fifth.Bus.mainAddr (.detect p)

theorem detAddr_injective : Function.Injective detAddr := /-impl-/ by
  intro p q he
  simp only [detAddr, Fifth.Bus.mainAddr, Fifth.Bus.region, Addr.child, List.cons.injEq,
    true_and, and_true] at he
  exact Fifth.Bus.Calc.detect.inj (Sum.inl.inj (Encodable.encode_injective he))

end OAI.MathematicalPhysics.VacuumCollapse.StableAttractors.Ep
