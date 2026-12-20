module

public import OAI.NumberTheory.BSD.C04.Assembly.Output
public import OAI.NumberTheory.BSD.Central.Arith.Tests

public section
namespace OAI.NumberTheory.BSD.C04

open RankCircuits.EC

class AssemblyGap [RFClosed] : Prop where
  build (S : GRW → ArithSys) (uniform : ∃ t, ∀ b, (S b).A.TestsWith t) :
    ∃ S₀ : ArithSys, S₀.A.Dense ∧ S₀.A.Trimmed ∧ S₀.Tests ∧
      ∀ (E : Geo) (C : ℝ), 0 ≤ C → ∀ T : AgeError.Output,
        (∀ b : GRW, ∃ A : Ambient.{1,0} Sector,
            Nonempty (Realization (S b) A) ∧
            Nonempty (SecondDiagram E (goodPrimes E) C T b A)) →
        ∀ g : ℕ, Nonempty (Assembled S₀ E C T (Fin g))

end OAI.NumberTheory.BSD.C04
