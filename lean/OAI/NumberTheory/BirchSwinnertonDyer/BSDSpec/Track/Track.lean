module
public import OAI.NumberTheory.BirchSwinnertonDyer.BSDSpec.Track.Factorization
import OAI.NumberTheory.BirchSwinnertonDyer.BSD.P5.Behavior.Arithmetic.Arithmetic


public section

namespace OAI.NumberTheory.BirchSwinnertonDyer.BSDSpec.Track
open Abelian

theorem factorization : Factorization := by
  exact BSD.P5.Behavior.Arithmetic.factorization

theorem Eligible.of_proj {K : Type} [Field K] [NumberField K]
    {A : Points K} {e : A.Coeff} {D : EulerProduct K}
    (ha : A.IsAV) (he : IsIdempotentElem e) (h : IsProj A e D) : ∃ d, Eligible D d := by
  obtain ⟨H, Hp, -⟩ := factorization.choices _ ha
  let ℓ : Nat.Primes := ⟨2, Nat.prime_two⟩
  obtain ⟨alg⟩ := H.algebra ℓ
  obtain ⟨G⟩ := H.h1 ℓ
  obtain ⟨p, hp, -⟩ := Hp ℓ G
  exact ⟨_, Eligible.proj A e D ha he h ℓ G p hp⟩

end OAI.NumberTheory.BirchSwinnertonDyer.BSDSpec.Track
