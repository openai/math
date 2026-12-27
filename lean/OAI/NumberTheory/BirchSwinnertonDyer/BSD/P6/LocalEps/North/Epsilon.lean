module
public import OAI.NumberTheory.BirchSwinnertonDyer.BSD.P6.LocalEps.North.Wire
import OAI.NumberTheory.BirchSwinnertonDyer.BSD.P6.LocalEps.North.Glue
import OAI.NumberTheory.BirchSwinnertonDyer.BSD.P6.LocalEps.North.Orbit.Orbit
import OAI.NumberTheory.BirchSwinnertonDyer.BSD.P6.LocalEps.North.Implements
import OAI.NumberTheory.BirchSwinnertonDyer.BSD.P6.LocalEps.North.Crest

/-!
# Interpolation results
-/

@[expose] public noncomputable section

namespace OAI.NumberTheory.BirchSwinnertonDyer.BSD.P6.LocalEps.North

open Common Common.Hodge Module
open scoped BSD.ModuleTop

variable {p : Nat.Primes}

theorem interpolation (p : Nat.Primes) : Interpolation p := by
  exact glue (Orbit.bandLaw p) (Window.reach p) (hasMode p)

end OAI.NumberTheory.BirchSwinnertonDyer.BSD.P6.LocalEps.North
