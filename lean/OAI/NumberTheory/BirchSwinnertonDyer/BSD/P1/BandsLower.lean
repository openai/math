module

public import OAI.NumberTheory.BirchSwinnertonDyer.BSD.P1.BandsDefs
public import OAI.NumberTheory.BirchSwinnertonDyer.BSD.P1.Spectral
import OAI.NumberTheory.BirchSwinnertonDyer.BSD.P1.Bands.Weil


public section

namespace OAI.NumberTheory.BirchSwinnertonDyer.BSD.P1

open Filter Set

variable (K : Type) [Field K] [NumberField K] [IsGalois ℚ K]

theorem weil_two_band :
    ∃ C : ℝ, 0 < C ∧ ∀ᶠ t in atTop, ∃ b ∈ Ico (1:ℝ) 2, ∀ g : Gal(K/ℚ),
      -C * (1 + t) ≤ weil K (unitBand 0 0 1 + b • unitBand 0 t g) := by
  exact Bands.weil_two_band K

theorem weil_many_band :
    ∃ (C T : ℝ) (b θ : ℝ → ℝ), 0 < C ∧
      (∀ t, T ≤ t → 1 ≤ t * b t ∧ t * b t ≤ 2) ∧
      (∀ t, θ t ∈ Icc 0 (1/100)) ∧ Tendsto θ atTop (nhds 0) ∧
      ∀ s : Finset ℝ, (∀ t ∈ s, T ≤ t) →
        (s : Set ℝ).Pairwise (fun x y => 3 ≤ |x - y|) → ∀ g : ℝ → Gal(K/ℚ),
        -C * (1 + ∑ t ∈ s, t * b t ^ 2) ≤
          weil K (unitBand 0 0 1 + ∑ t ∈ s, b t • unitBand (θ t) t (g t)) := by
  exact Bands.weil_many_band K

end OAI.NumberTheory.BirchSwinnertonDyer.BSD.P1
