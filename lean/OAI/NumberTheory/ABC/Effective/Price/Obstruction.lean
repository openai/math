module

public import OAI.NumberTheory.ABC.Effective.Controlled
public import OAI.NumberTheory.ABC.Cost.Data

@[expose] public section

namespace OAI.NumberTheory.ABC.Effective.Price
open ABC

/-- Incompatibility of decoding, saving at one target and a supply
of cheaper congruent replacements. -/
def Obstruction : Prop :=
  ∀ (p : Params) {K : Type} [Field K] [NumberField K] (d : Cost.Data K p.σ p.Label),
    Controlled p d.toLooseProbeData →
    Real.log (Fintype.card d.D) ≤ p.H ^ 3 →
    (∀ ℓ : p.primes, ∀ j, Transport.red ℓ (d.R (some ℓ) j) = Transport.red ℓ (d.R none j)) →
    (∀ f : Fin p.σ.N → p.Label, (d.restrict f).Decodable) →
    False

end OAI.NumberTheory.ABC.Effective.Price
