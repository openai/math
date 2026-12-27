module
public import OAI.NumberTheory.BirchSwinnertonDyer.BSDSpec.Recovery.Target.Flux
import OAI.NumberTheory.BirchSwinnertonDyer.BSDSpec.Recovery.Prime.Joint

/-!
# Energy in a unit interval
-/

namespace OAI.NumberTheory.BirchSwinnertonDyer.BSDSpec.Recovery.Prime

open Filter

public theorem energy (T U : Target) (h : ¬ T.A.Isogenous U.A)
    (g : ℕ) (hg : 1 ≤ g) (ht : T.g ≤ g) (hu : U.g ≤ g)
    (κ : ℝ) (hκ : 0 < κ) (hk : κ < 1/(16*(g:ℝ)^2)) :
    ∃ c : ℝ, 0 < c ∧
      ∀ᶠ v : ℝ in atTop, ∃ s : Finset ℕ,
        (∀ p ∈ s, p.Prime ∧ Real.log p ∈ Set.Ico v (v+1)) ∧
        c*v*Real.exp (-(1 - 2*κ)*v) ≤ ∑ p ∈ s, (T.flux p - U.flux p)^2 := by
  exact unit_impl T U h g hg ht hu κ hκ hk

end OAI.NumberTheory.BirchSwinnertonDyer.BSDSpec.Recovery.Prime
