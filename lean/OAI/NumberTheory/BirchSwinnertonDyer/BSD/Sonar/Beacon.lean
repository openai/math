module

public import OAI.NumberTheory.BirchSwinnertonDyer.BSD.Sonar.Radio
public import OAI.NumberTheory.BirchSwinnertonDyer.BSDSpec.Abelian.Arithmetic
import OAI.NumberTheory.BirchSwinnertonDyer.BSD.Sonar.Reception.Reception

/-!
# Explicit formula after nonvanishing
-/

@[expose] public section
noncomputable section

namespace OAI.NumberTheory.BirchSwinnertonDyer.BSD.Sonar

open BSDSpec Abelian BSDSpec.Sonar
open Filter Set MeasureTheory
open scoped Topology ContDiff ComplexConjugate

variable {K : Type} [Field K] [NumberField K]

variable {A : Points K} {b : A.Coeff} {D : EulerProduct K} {m : ℂ → ℝ}

theorem beacon (ha : A.IsAV) (hd : IsEuler A D) (hm : Marks D m) :
    Beacon q (tones D) m := by
  exact Reception.beacon ha hd hm

theorem beacon_proj (ha : A.IsAV) (hb : IsIdempotentElem b)
    (hd : IsProj A b D) (hm : Marks D m) :
    Beacon q (tones D) m := by
  exact Reception.beacon_proj ha hb hd hm

theorem marks_zero (ha : A.IsAV) (hd : IsEuler A D) (hm : Marks D m) :
    m 0 = A.rank := by
  exact Reception.marks_zero ha hd hm

end OAI.NumberTheory.BirchSwinnertonDyer.BSD.Sonar
