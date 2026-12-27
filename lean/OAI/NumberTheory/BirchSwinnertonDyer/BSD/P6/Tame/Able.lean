module

public import OAI.NumberTheory.BirchSwinnertonDyer.BSD.P6.Tame.Disk
public import OAI.NumberTheory.BirchSwinnertonDyer.BSD.Common.Data
import OAI.NumberTheory.BirchSwinnertonDyer.BSD.P6.Tame.Able.Wind

/-!
# Split approximation via theta
-/

set_option autoImplicit false

namespace OAI.NumberTheory.BirchSwinnertonDyer.BSD.P6.Tame

open Common

/-- The Tate parameter gives approximation by split factors with a fixed splitting
field per function. -/
public theorem torch_able {E : EC ℚ} {p q : Nat.Primes} (T : Torch E p q)
    (C : E.Capstan q) (hc : C.Theta) (e : T.t = C.t) :
    T.Able := by
  exact Able.finish T C hc e

end OAI.NumberTheory.BirchSwinnertonDyer.BSD.P6.Tame
