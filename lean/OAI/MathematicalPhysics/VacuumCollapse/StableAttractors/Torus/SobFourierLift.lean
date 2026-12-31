module

public import OAI.MathematicalPhysics.VacuumCollapse.StableAttractors.Torus.SobFourierOffset

@[expose] public section
noncomputable section

namespace OAI.MathematicalPhysics.VacuumCollapse.StableAttractors.Torus

set_option autoImplicit false

/-- Level shifting by the offset Sobolev weight. -/
def liftR {d : ℕ} {ι : Type} (R j : ℝ) (u : ι → D d) : ι → D d :=
  fun i k => wtR R k ^ j • u i k

end OAI.MathematicalPhysics.VacuumCollapse.StableAttractors.Torus
