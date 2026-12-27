module

public import OAI.NumberTheory.BirchSwinnertonDyer.BSDSpec.Timepiece.Reed.Literal
public import OAI.NumberTheory.BirchSwinnertonDyer.BSD.Common.Hodge.Cp
import OAI.NumberTheory.BirchSwinnertonDyer.BSDSpec.Timepiece.Reed.Primed.Witness

/-! Non-vacuity via arithmetic. -/

public section

namespace OAI.NumberTheory.BirchSwinnertonDyer

open BSD Common.Hodge _root_.CategoryTheory CategoryTheory

namespace BSDSpec.Timepiece.Reed.Primed

theorem witness (p : Nat.Primes) :
    ∃ (C : Type 1) (_ : SmallCategory C) (_ : Abelian C)
      (len : C → ℝ) (L : Levels) (M : Type) (W : Windows p len L)
      (S : Stack (Cp p) M W), Gauge len ∧ L.set = Set.univ ∧ Gauss S := by
  exact witness' p

end BSDSpec.Timepiece.Reed.Primed

end OAI.NumberTheory.BirchSwinnertonDyer
