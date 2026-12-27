module
public import OAI.NumberTheory.BirchSwinnertonDyer.BSD.P6.Tame.Edge
public import OAI.NumberTheory.BirchSwinnertonDyer.BSD.Common.EC.CoeffDefs
public import OAI.NumberTheory.BirchSwinnertonDyer.BSD.P4.FlowPool
public import OAI.NumberTheory.BirchSwinnertonDyer.BSD.P4.Coeff.Shift
import OAI.NumberTheory.BirchSwinnertonDyer.BSD.P6.Tame.Wall.Finish

/-!
# The tame test and the local condition

For a local cocycle, an edge with the tame test and
point-pairing property implies the local condition.
We also include that the condition holds automatically
at places of degree two (degree of local Euler polynomial).
-/

namespace OAI.NumberTheory.BirchSwinnertonDyer.BSD.P6.Tame

open Common

public theorem Flood.sponge {E : EC ℚ} {p q : Nat.Primes} {y : Seas E p q}
    (h : Flood E p q y) (hs : E.degree q = 2 ∨ ∃ σ, Edge E p q σ y) :
    (E.cof.shift 1).rowCast p y ∈ (E.cof.shift 1).sponge p q := by
  exact Wall.finish h hs

end OAI.NumberTheory.BirchSwinnertonDyer.BSD.P6.Tame
