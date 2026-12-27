module

public import OAI.NumberTheory.BirchSwinnertonDyer.BSD.Sonar.EarlyReady.Early
public import OAI.NumberTheory.BirchSwinnertonDyer.BSDSpec.Abelian.Restriction
import OAI.NumberTheory.BirchSwinnertonDyer.BSD.Sonar.Cut.Flotilla
import OAI.NumberTheory.BirchSwinnertonDyer.BSDSpec.Abelian.Strong
import OAI.NumberTheory.BirchSwinnertonDyer.Independence


public section

noncomputable section

namespace OAI.NumberTheory.BirchSwinnertonDyer.BSD.Sonar

open BSDSpec.Abelian
open BSDSpec.Sonar MeasureTheory Filter
open scoped ENNReal Topology ComplexConjugate

variable {K : Type} [Field K] [NumberField K] {A : Points K}

theorem sharp : Sharp := by
  exact Cut.launch strong independence

theorem early_ready (hA : A.IsAV) {m} (hm : Marks A.euler m) :
    EarlyReady A m 2 (A.res ℚ) := by
  exact Cut.ready strong independence hA hm

theorem sound (hA : A.IsAV) {m} (hm : Marks A.euler m) :
    ∃ C : ℝ,
      let F := fun y => step (A.res ℚ) y - A.rank * y + C
      Cut.Banker (early_ready hA hm).shoal F ∧ (error A - F) =O[atTop] fun y => y⁻¹ := by
  exact Cut.sounded strong independence hA hm

end OAI.NumberTheory.BirchSwinnertonDyer.BSD.Sonar
