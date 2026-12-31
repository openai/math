module
public import OAI.MathematicalPhysics.VacuumCollapse.StableAttractors.FifthCircuitSyntax
public import OAI.MathematicalPhysics.VacuumCollapse.StableAttractors.Ep.FifthPrices
meta import OAI.MathematicalPhysics.VacuumCollapse.StableAttractors.Price.Lex

/-!
# DAC hardware interface constants
-/

@[expose] public section
noncomputable section

namespace OAI.MathematicalPhysics.VacuumCollapse.StableAttractors.Fifth.Dac

set_option autoImplicit false

open scoped Price

variable [Epoch]

/-- DAC working price (Logic.2). -/
@[price_unfold] def U : ℝ := 1000 * Ep.s

/-- The final DAC decode port. We quote this output at decode price, i.e. at
working price plus the decode factor, so that downstream equipment does
not have to include the factor. -/
def output (id : Addr) : Socket where
  id := id
  zone := .dac
  strong := false
  price := U + 4 * Ep.ε
  thick := false

/-- DAC oscillator feedback cut. -/
def cut (r : Addr) : Socket where
  id := r.slot ()
  zone := .dac
  strong := false
  price := 4 * U
  thick := false
  cut := true

/-- Upper bound on gate depth of one DAC unit. -/
@[price_unfold] def depth : ℕ := Epoch.num 17000000 ^ 20

end OAI.MathematicalPhysics.VacuumCollapse.StableAttractors.Fifth.Dac
