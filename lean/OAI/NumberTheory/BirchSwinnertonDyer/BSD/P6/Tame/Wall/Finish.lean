module

public import OAI.NumberTheory.BirchSwinnertonDyer.BSD.P6.Tame.Edge
public import OAI.NumberTheory.BirchSwinnertonDyer.BSD.Common.EC.CoeffDefs
public import OAI.NumberTheory.BirchSwinnertonDyer.BSD.P4.FlowPool
public import OAI.NumberTheory.BirchSwinnertonDyer.BSD.P4.Coeff.Shift
import OAI.NumberTheory.BirchSwinnertonDyer.BSD.P6.Tame.Wall.Order
import OAI.NumberTheory.BirchSwinnertonDyer.BSD.P6.Tame.Able
import OAI.NumberTheory.BirchSwinnertonDyer.BSD.P6.Tame.Quench
import OAI.NumberTheory.BirchSwinnertonDyer.BSD.Common.EC.Capstan.Degree

namespace OAI.NumberTheory.BirchSwinnertonDyer.BSD.P6.Tame.Wall

open Common

public theorem finish {E : EC ℚ} {p q : Nat.Primes} {y : Seas E p q}
    (h : Flood E p q y) (hs : E.degree q = 2 ∨ ∃ σ, Edge E p q σ y) :
    (E.cof.shift 1).rowCast p y ∈ (E.cof.shift 1).sponge p q := by
  refine reduce h fun C T hc e => ?_
  obtain ⟨_,hσ⟩ := hs.resolve_left C.degree_ne
  exact hσ.quench T (torch_able T C hc e)

end OAI.NumberTheory.BirchSwinnertonDyer.BSD.P6.Tame.Wall
