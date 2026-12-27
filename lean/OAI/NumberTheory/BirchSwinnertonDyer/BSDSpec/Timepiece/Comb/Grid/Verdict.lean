module
public import OAI.NumberTheory.BirchSwinnertonDyer.BSDSpec.Timepiece.Comb.Verdict
public import OAI.NumberTheory.BirchSwinnertonDyer.BSD.SharedCat.LengthDefs
public import OAI.NumberTheory.BirchSwinnertonDyer.BSDSpec.Timepiece.Comb.Calculus
import OAI.NumberTheory.BirchSwinnertonDyer.BSDSpec.Timepiece.Comb.Force
import OAI.NumberTheory.BirchSwinnertonDyer.BSDSpec.Timepiece.Comb.Assemble

/-!
# Comb verdict
-/

@[expose] public noncomputable section

namespace OAI.NumberTheory.BirchSwinnertonDyer.BSDSpec.Timepiece.Comb

open _root_.CategoryTheory CategoryTheory BSD.SharedCat

theorem Grid.verdict {C : Type*} [Category* C] [Abelian C] [Length C] [Length.Complete C]
    {X : C} (p : Nat.Primes) (G : Grid (End X)) (hk : ((p:ℕ) : End X) = 0) :
    Verdict len p G := by
  exact assemble hk (fun _ => Weft.signals hk)

end OAI.NumberTheory.BirchSwinnertonDyer.BSDSpec.Timepiece.Comb
