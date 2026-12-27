module

public import OAI.NumberTheory.BirchSwinnertonDyer.BSD.P2.Period
public import OAI.NumberTheory.BirchSwinnertonDyer.BSD.P2.H.Shifts

@[expose] public noncomputable section

namespace OAI.NumberTheory.BirchSwinnertonDyer.BSD.P2.H

def Arith.sector (A : Arith) [Shifts A] : Sector → Shift A
  | .whole p => A.shiftP p
  | .single F v => A.shiftAt F (.finite v)

/-- The tests on cuts in an arithmetic system.
The containment tests are intended only on rational cuts. -/
def cutTests {A : Arith} [Shifts A] (X : A.C) : LocTests (Cut X) where
  costLe S r := Rational S ∧ -cutDeg S ≤ r
  span v K S T := ∀ d : ℝ, sat K ≤ sat S ⊔ sat T ⊔ (A.sector v d).down X
  le v d S T := sat S ≤ sat T ⊔ (A.sector v d).down X

end OAI.NumberTheory.BirchSwinnertonDyer.BSD.P2.H
