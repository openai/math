module
public import OAI.NumberTheory.BirchSwinnertonDyer.BSDSpec.P8.Law.StatementsP8LawArithmetic

import OAI.NumberTheory.BirchSwinnertonDyer.BSD.P8.Law.RuleMaker
import OAI.NumberTheory.BirchSwinnertonDyer.BSD.P8.Law.Distribution

/-!
# The arithmetic conclusions
-/

namespace OAI.NumberTheory.BirchSwinnertonDyer

open BSD.Common BSD.P8.Law

namespace BSDSpec.P8.Law

open Abelian

private theorem ar (A : AV ℚ) (p : Nat.Primes) (P : Biext A.toGS A.toGS)
    (hy : Hypotheses A.spec p P.spec) : Arithmetic A.spec p P.spec := by
  obtain ⟨ha,h,⟨d⟩⟩ := hypotheses_spec.mp hy
  obtain ⟨t,ht⟩ := h.rules
  have hf := h.flat d.ss t d.small
  apply usingHaar
  intro _ _ μ _ _
  refine {
    selmer := fun q _ => card_minimal A p q
    original := h.original
    stability := h.stability
    oriented := oriented h.odd
    contact := ht.unique
    contact_test := ht.test
    basis := spec_basis A
    multiplier := h.multiplier
    pass := h.pass
    density := ?_
    elliptic_eq := ?_
    asymptotic := ?_
    fixed := ?_
    conditional_density := ?_
    uniform := ht.uniform hf }
  · rw [A.spec_dim]
    exact ht.density μ (Set.Subset.refl _) (represents_split A p) (d.on_split μ h ha t)
  · intro e
    rw [e]
    exact Count.elliptic_eq _ _
  · exact Count.asymptotic _ _ _ hy.pos
  · intro σ q hq
    have e := fixed_prime hq
    unfold Modn at e
    exact e
  · intro σ hσ
    exact ⟨_, fixed_card A p σ, ht.density μ (fun _ m => m.1)
      (represents_linear A p σ hσ) (d.on_linear μ h ha t σ)⟩

public theorem arithmetic (E : Points ℚ) (ℓ : Nat.Primes) (P : BiLine E E)
    (h : Hypotheses E ℓ P) : Arithmetic E ℓ P := by
  have f (A : AV ℚ) (P : BiLine A.spec A.spec) :
      Hypotheses A.spec ℓ P → Arithmetic A.spec ℓ P := by
    obtain ⟨P,rfl⟩ := Biext.spec_surjective P
    exact ar A ℓ P
  exact f h.av.av P h

end BSDSpec.P8.Law

end OAI.NumberTheory.BirchSwinnertonDyer
