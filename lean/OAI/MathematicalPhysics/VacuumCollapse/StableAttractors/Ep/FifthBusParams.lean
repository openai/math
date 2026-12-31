module

public import OAI.MathematicalPhysics.VacuumCollapse.StableAttractors.SecondRate
public meta import OAI.MathematicalPhysics.VacuumCollapse.StableAttractors.Price.Lex

/-!
# Feedback bus prices

The cut and actuator drive slots are normalized at price `WBus` in the
external rule, but inside the circuit these sockets are *derated* to `wBus`:
a reference charge of this price is cheaper by `qbar*s`. Thus at the circuit
price the unit external memory slot looks small, and rough high-frequency
detector tests are permitted even if they yield a large external reading.
-/

@[expose] public section
noncomputable section

namespace OAI.MathematicalPhysics.VacuumCollapse.StableAttractors.Ep

set_option autoImplicit false

open scoped Price

variable [Epoch]

@[price_unfold] def qbar : ℝ := q - j

@[price_unfold] def WBus : ℝ := 500 * (q*s)

@[price_unfold] def wBus : ℝ := WBus - qbar*s

end OAI.MathematicalPhysics.VacuumCollapse.StableAttractors.Ep
