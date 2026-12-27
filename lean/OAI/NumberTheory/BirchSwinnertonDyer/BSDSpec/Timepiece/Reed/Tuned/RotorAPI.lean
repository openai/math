module

public import OAI.NumberTheory.BirchSwinnertonDyer.BSDSpec.Timepiece.Reed.Tuned.VanishingAPI
public import OAI.NumberTheory.BirchSwinnertonDyer.BSD.P3.Marker
import OAI.NumberTheory.BirchSwinnertonDyer.BSDSpec.Timepiece.Reed.Rotor.Amplify

/-! Obtaining standard-width auxiliaries. -/

@[expose] public section
noncomputable section

namespace OAI.NumberTheory.BirchSwinnertonDyer

open Filter Topology
namespace BSDSpec.Timepiece.Reed

open _root_.CategoryTheory CategoryTheory Limits BSD Common.Hodge SharedCat P3 Jump

variable {p : Nat.Primes} {C : Type 1} [SmallCategory C] [Abelian C]
  [Length C] [Length.Complete C] {M : Type} {L : Levels}
  {W : Windows p (len : C → ℝ) L} {τ : Tuning} {S : Stack (Cp p) M W}

/-- With unbounded widths we can get auxiliaries of *specified* widths
by passing to a new system, still protecting a given reserve E. -/
theorem Tuned.amplify (h : Tuned τ S) (E : Set M) (he : Wide S.width Eᶜ) :
    ∃ S' : Stack (Cp p) M W, Tuned τ S' ∧
      (∃ κ : Marker → M, Function.Injective κ ∧
        ∀ m, κ m ∉ E ∧ S'.width (κ m) = (m.width : ℝ)) ∧
      ∀ μ ∈ E, S'.width μ = S.width μ ∧ ∀ i, S'.keys.op i μ = S.keys.op i μ := by
  exact Rotor.reserve h E he

end BSDSpec.Timepiece.Reed

end OAI.NumberTheory.BirchSwinnertonDyer
