module

public import OAI.NumberTheory.BirchSwinnertonDyer.BSD.Common.BrauerInvariant
public import OAI.NumberTheory.BirchSwinnertonDyer.BSD.Common.MuS
public import OAI.NumberTheory.BirchSwinnertonDyer.BSD.Common.CompactSES
public import OAI.NumberTheory.BirchSwinnertonDyer.BSD.Common.Units
import OAI.NumberTheory.BirchSwinnertonDyer.BSD.Common.PTHigh.Roots

/-!
# Degree-two localization for roots of unity
-/

public section

namespace OAI.NumberTheory.BirchSwinnertonDyer.BSD.Common.muS

variable {K : Type} [Field K] [NumberField K] [Places K]
    {S : Finset Nat.Primes} {n : ℕ} (hn : SupportedOn S n) (r : Ref K)

/-- Image of localization is the reciprocity kernel. -/
theorem range_locH [Fintype (SPlace K S)] (x : (muS K n hn).localH r 2) :
    x ∈ Set.range ((muS K n hn).locH r 2) ↔
      ∑ v : SPlace K S, muInv v.val.Completion n
        ((atPlace K n hn r v.val).H 2 ((muS K n hn).localProj r v 2 x)) = 0 := by
  exact PTHigh.mu_range r hn x

/-- If the outer class group is trivial, localization is also injective. -/
theorem injective_locH (h : PrincipalOut K S) :
    Function.Injective ((muS K n hn).locH r 2) := by
  exact PTHigh.mu_inj r hn h

end OAI.NumberTheory.BirchSwinnertonDyer.BSD.Common.muS
