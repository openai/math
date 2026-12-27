module
public import OAI.NumberTheory.BirchSwinnertonDyer.BSD.P1.EnergyDefs
public import OAI.NumberTheory.BirchSwinnertonDyer.BSD.P1.FourierBasic
import OAI.NumberTheory.BirchSwinnertonDyer.BSD.P1.Difference

public section

namespace OAI.NumberTheory.BirchSwinnertonDyer.BSD.P1

theorem spectralEnergy_lower {L : ℝ} (hL : 0 < L) :
    ∃ c > 0, ∀ (K : Type) [Field K] [NumberField K] [IsGalois ℚ K]
      (f : Gal(K/ℚ) → ℝ → ℝ), BVTest f → ∀ a,
      (∀ g, Function.support (f g) ⊆ Set.Icc a (a+L)) →
      c * l2Sq f ≤ spectralEnergy K f := by
  exact Difference.lower hL

end OAI.NumberTheory.BirchSwinnertonDyer.BSD.P1
