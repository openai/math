module

public import OAI.NumberTheory.BirchSwinnertonDyer.BSDSpec.Timepiece.Reed.Record
import OAI.NumberTheory.BirchSwinnertonDyer.BSDSpec.Timepiece.Reed.Depth

public section

namespace OAI.NumberTheory.BirchSwinnertonDyer.BSDSpec.Timepiece.Reed

open _root_.CategoryTheory CategoryTheory BSD SharedCat BSD.Common.Hodge

theorem Tuned.laws {C : Type 1} [SmallCategory C] [Abelian C] [Length C] [Length.Complete C]
    {p : Nat.Primes} {M : Type} {L : Levels} {W : Windows p (len : C → ℝ) L}
    {S : Stack (Cp p) M W} {τ : Tuning} (h : Tuned τ S) :
    S.Laws τ := by
  exact h.all_laws

end OAI.NumberTheory.BirchSwinnertonDyer.BSDSpec.Timepiece.Reed
