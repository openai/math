module

public import OAI.NumberTheory.BirchSwinnertonDyer.BSD.P3.Raw.High
import OAI.NumberTheory.BirchSwinnertonDyer.BSD.P3.Night.Release


public section

namespace OAI.NumberTheory.BirchSwinnertonDyer.BSD.P3.Raw

open Common

variable {C : P4.Context} {S : Finset Nat.Primes}
    {K : Type} [Field K] [NumberField K] [Places K] {J : Finset ℝ}

theorem fcubed_rational (D : Sheet C) (live : (J : Set ℝ) ⊆ C.model.axes) :
    FCubed (rational S) D J := by
  exact Night.fcubed D live

theorem fcubed_geographic
    (i : AlgebraicClosure ℚ →ₐ[ℚ] AlgebraicClosure K)
    (h : FieldUnram ℚ K S) (r : Ref K)
    (two : ⟨2, Nat.prime_two⟩ ∈ S)
    (D : Sheet C) (live : (J : Set ℝ) ⊆ C.model.axes) (ne : J.Nonempty) :
    FCubed (geographic i h r) D J :=
  geographic_fcubed i h r two D live ne
    (fun _ _ _ l _ => fcubed_rational D l)

end OAI.NumberTheory.BirchSwinnertonDyer.BSD.P3.Raw
