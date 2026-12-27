module

public import OAI.NumberTheory.BirchSwinnertonDyer.BSDSpec.Conductor.Character.Defs


@[expose] public section
noncomputable section

namespace OAI.NumberTheory.BirchSwinnertonDyer.BSDSpec.P8.Packet

open Conductor Abelian

structure Examples (A : Points ℚ) : Prop where
  vanishing (q : Nat.Primes) : q.val = 191 →
    Nonempty (Character q 5) ∧ ∀ χ : Character q 5,
      χ.Sound A ∧ χ.V A = 0 ∧
      ∀ z : ℂ, IsPrimitiveRoot z 5 → χ.L A z = 0 ∧ χ.theta A z = 0
  three (q : Nat.Primes) : q.val = 241 →
    Nonempty (Character q 5) ∧ ∀ χ : Character q 5,
      χ.Sound A ∧ χ.V A = 2^4 * 5^3 * 11^2 ∧
      ∀ z : ℂ, IsPrimitiveRoot z 5 → χ.L A z ≠ 0 ∧
        let w := χ.dir z 7
        χ.theta A z = 16 + 2*w - 2*w^2 - 16*w^3

end OAI.NumberTheory.BirchSwinnertonDyer.BSDSpec.P8.Packet
