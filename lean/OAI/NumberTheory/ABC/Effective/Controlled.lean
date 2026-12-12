module

public import OAI.NumberTheory.ABC.Effective.Params
public import OAI.NumberTheory.ABC.Probes

/-!
# Control conditions for probes

Shared by the statement of our version of the one-target
criterion and the statement of the underlying price obstruction.
-/

@[expose] public section

namespace OAI.NumberTheory.ABC.Effective

open ABC NumberField
open Real (log)

/-- Conditions on a system of probes indexed by one target and its cheap
replacements. In particular: a price saving at the target, and congruences
for each replacement at its indexing prime. -/
structure Controlled (P : Params) {K : Type} [Field K] [NumberField K]
    (d : LooseProbeData K P.σ P.Label) : Prop where
  height : d.h = P.height
  row : log (Fintype.card d.Row) ≤ P.X ^ 5
  col : log (Fintype.card d.Col) ≤ P.X ^ 5
  saving : d.Saves none
  congr (ℓ : P.primes) (l : d.Alt) (r : d.Row) (c : d.Col) :
    (ℓ.val : 𝓞 K) ∣ d.probe none l r c - d.probe (some ℓ) l r c

end OAI.NumberTheory.ABC.Effective
