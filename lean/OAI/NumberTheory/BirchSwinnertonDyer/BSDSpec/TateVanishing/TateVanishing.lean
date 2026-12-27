module

public import OAI.NumberTheory.BirchSwinnertonDyer.BSDSpec.Laurent.Survey
public import Mathlib.NumberTheory.Cyclotomic.CyclotomicCharacter


@[expose] public section

noncomputable section

namespace OAI.NumberTheory.BirchSwinnertonDyer.BSDSpec.TateVanishing

set_option autoImplicit false

open SAC Laurent
local instance factPrime (p : Nat.Primes) : Fact p.val.Prime := ⟨p.prop⟩

def twist (p : Nat.Primes) (m : ℕ) (g : G) : ℚ_[p] :=
  ((cyclotomicCharacter Qbar p g.toRingEquiv).val : ℚ_[p]) ^ m

def Theorem : Prop :=
  ∀ (S : Finset Nat.Primes) (p : Nat.Primes), p ∈ S →
    ∀ m : ℕ, 2 ≤ m →
      ∀ z : G → G → ℚ_[p],
        Continuous (Function.uncurry z) →
        (∀ g h i j : G, Trivial S i → Trivial S j → z (g * i) (h * j) = z g h) →
        (∀ g h k : G, twist p m g * z h k - z (g * h) k + z g (h * k) - z g h = 0) →
          ∃ b : G → ℚ_[p],
            Continuous b ∧
            (∀ g i : G, Trivial S i → b (g * i) = b g) ∧
            (∀ g h : G, twist p m g * b h - b (g * h) + b g = z g h)

end OAI.NumberTheory.BirchSwinnertonDyer.BSDSpec.TateVanishing
