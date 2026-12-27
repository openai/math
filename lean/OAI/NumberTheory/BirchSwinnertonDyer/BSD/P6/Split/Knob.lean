module
public import OAI.NumberTheory.BirchSwinnertonDyer.BSD.P6.Split.Z
import OAI.NumberTheory.BirchSwinnertonDyer.BSD.P6.Split.Dial.Dial

/-!
Primitive-count input from the class number formula.
-/

@[expose] public noncomputable section

set_option maxHeartbeats 40000

namespace OAI.NumberTheory.BirchSwinnertonDyer.BSD.P6.Split

theorem primed {p : Nat.Primes} (hp : p.val ≠ 2) : Primed (p:=p) z := by
  exact Dial.primed hp

end OAI.NumberTheory.BirchSwinnertonDyer.BSD.P6.Split
