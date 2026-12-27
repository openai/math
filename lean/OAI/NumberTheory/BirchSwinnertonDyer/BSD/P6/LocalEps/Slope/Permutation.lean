module
public import OAI.NumberTheory.BirchSwinnertonDyer.BSD.P6.LocalEps.Output
public import OAI.NumberTheory.BirchSwinnertonDyer.BSD.Common.Hodge.Base.DiscTower
import OAI.NumberTheory.BirchSwinnertonDyer.BSD.P6.LocalEps.Ends.PermutationImpl

/-!
# Calibration on permutation characters
-/

public section

namespace OAI.NumberTheory.BirchSwinnertonDyer.BSD.P6.LocalEps

open Common Hodge

variable {p : Nat.Primes}

theorem Slope.permutation (S : Slope p) (K : Base p) :
    ∃ (e : ℕ) (A : CRep ℚ_[p] (Gp p))
      (_ : Module.Finite ℚ_[p] A) (_ : IsModuleTopology ℚ_[p] A),
      0 < e ∧ (Set.range A.ρ).Finite ∧
      (∀ g ∈ localInertia ℚ_[p], A.ρ.character g =
        (e * Representation.permCount K.iota.toMonoidHom.range g : ℚ_[p])) ∧
      S.s (A.tateTwist p 1) = (e : ℝ) * K.discVal := by
  exact Ends.permutation S K

end OAI.NumberTheory.BirchSwinnertonDyer.BSD.P6.LocalEps
