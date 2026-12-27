module
public import OAI.NumberTheory.BirchSwinnertonDyer.BSD.P3.Dyad.Internal.Lane
import all OAI.NumberTheory.BirchSwinnertonDyer.BSD.P3.Dyad.Defs
public import OAI.NumberTheory.BirchSwinnertonDyer.BSD.P3.Dyad.Defs

public section

namespace OAI.NumberTheory.BirchSwinnertonDyer

open _root_.CategoryTheory CategoryTheory

namespace BSD.P3.Dyad.Internal

open Vol

universe u
variable {P : Probe.{u}} [P.Saturated]

theorem τ_eq (X : Duo P) : τ X = tors X := by
  rfl

theorem L_eq {X : Ban ℝ P} (f : X ⟶ X) : L f = det f := by
  rfl

end BSD.P3.Dyad.Internal

end OAI.NumberTheory.BirchSwinnertonDyer
