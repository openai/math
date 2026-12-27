module
public import OAI.NumberTheory.BirchSwinnertonDyer.BSD.P2.Amplification.Defs
public import OAI.NumberTheory.BirchSwinnertonDyer.BSD.P2.Profile.Defs
import OAI.NumberTheory.BirchSwinnertonDyer.BSD.P2.Amplification.Gain

public section

namespace OAI.NumberTheory.BirchSwinnertonDyer.BSD.P2.Amplification

theorem Bounds.eq_energy {F : Level} {primes : Set Nat.Primes} {E : Profile → ℝ}
    (h : Bounds F primes E) {p} (hp : Good F p) : E p = p.energy := by
  exact final h hp

end OAI.NumberTheory.BirchSwinnertonDyer.BSD.P2.Amplification
