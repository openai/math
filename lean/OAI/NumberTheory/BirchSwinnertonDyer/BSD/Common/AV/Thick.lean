module
public import OAI.NumberTheory.BirchSwinnertonDyer.BSD.Common.AV.ThickDefs
import OAI.NumberTheory.BirchSwinnertonDyer.BSD.P8.Law.ThickImpl


public noncomputable section

namespace OAI.NumberTheory.BirchSwinnertonDyer.BSD.Common

open _root_.CategoryTheory CategoryTheory Filter

/-- For large p with a nontrivial scalar and a compatible nonsingular
direction, use the commutator action to guarantee stability often. -/
theorem AV.eventually_thick (E : AV ℚ) (P : Biext E.toGS E.toGS)
    (hd : P.IsDuality) (hs : P.IsAdjoint P.flip (𝟙 _) (𝟙 _)) :
    ∀ᶠ p : Nat.Primes in cofinite,
      (∃ c : ZMod p.val, c ≠ 1 ∧ ∃ σ, ∀ v, E.ρₙ p.val σ v = c • v) →
      E.Direction P p → E.Thick p := by
  exact P8.Law.often_thick E P hd hs

end OAI.NumberTheory.BirchSwinnertonDyer.BSD.Common
