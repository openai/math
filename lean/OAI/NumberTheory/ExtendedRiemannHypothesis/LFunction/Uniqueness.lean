module

public import OAI.NumberTheory.ExtendedRiemannHypothesis.LFunction.EulerFactors
import OAI.NumberTheory.Transcendence.Arith.Thesis.Mero

/-!
# Euler denominators and L-functions in Corollary 1.2 are uniquely specified
-/

public section

namespace OAI.NumberTheory.ExtendedRiemannHypothesis

variable {K : Type} [Field K] [NumberField K]
variable {D D' : FinitePrime K → ℂ → ℂ}

theorem HasHeckeEulerFactors.unique {χ : HeckeCharacter K}
    (h : HasHeckeEulerFactors χ D) (h' : HasHeckeEulerFactors χ D') : D = D' := by
  funext v s
  obtain ⟨x, hx⟩ := h.exists_uniformizer v
  rw [h.formula v x hx, h'.formula v x hx]

theorem HasArtinEulerFactors.unique
    {F : Type} [Field F] [NumberField F] [Algebra K F] [IsGalois K F]
    {V : Type} [AddCommGroup V] [Module ℂ V] {ρ : Representation ℂ Gal(F/K) V}
    (h : HasArtinEulerFactors ρ D) (h' : HasArtinEulerFactors ρ D') : D = D' := by
  funext v s
  obtain ⟨w, hw⟩ := h.exists_prime v
  obtain ⟨g, hg⟩ := h.exists_frobenius w
  obtain ⟨_, hD⟩ := h.formula v w hw g hg
  obtain ⟨_, hD'⟩ := h'.formula v w hw g hg
  rw [hD, hD']

open Filter
open scoped Topology

theorem IsLFunction.unique {S : Finset (FinitePrime K)} {L L' : ℂ → ℂ}
    (h : IsLFunction D S L) (h' : IsLFunction D S L') : L = L' := by
  apply OAI.NumberTheory.Transcendence.Arith.Thesis.meroNF_ext (x := 2) h.nf h'.nf
  have hr : ∀ᶠ s : ℂ in 𝓝[≠] 2, 1 < s.re :=
    eventually_nhdsWithin_of_eventually_nhds
      (Complex.continuous_re.continuousAt.eventually (lt_mem_nhds (by norm_num)))
  exact hr.mono fun s hs => (h.euler s hs).unique (h'.euler s hs)

end OAI.NumberTheory.ExtendedRiemannHypothesis
