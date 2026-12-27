module

public import OAI.NumberTheory.BirchSwinnertonDyer.BSDSpec.Abelian.Points.Count
public import OAI.NumberTheory.BirchSwinnertonDyer.BSD.Sonar.Signal

import OAI.NumberTheory.BirchSwinnertonDyer.BSDSpec.Abelian.ToneImpl.ToneImpl

/-! # Tone API -/

public section

namespace OAI.NumberTheory.BirchSwinnertonDyer.BSDSpec.Abelian.Points.IsAV

open BSD.Sonar Sonar
open scoped ComplexConjugate

variable {K : Type} [Field K] [NumberField K] {A : Points K}

theorem shape (h : A.IsAV) : A.CountShape := by
  exact ToneImpl.shape h

theorem wellTuned (h : A.IsAV) (v) : WellTuned (A.euler v) (q v) (2 * A.dim) := by
  exact ToneImpl.wellTuned h v

theorem wellTuned_proj (h : A.IsAV) {e : A.Coeff} {D : EulerProduct K}
    (he : IsIdempotentElem e) (hD : IsProj A e D)
    (v) : WellTuned (D v) (q v) (2 * A.dim) := by
  exact ToneImpl.wellTuned_proj h he hD v

theorem map_conj (h : A.IsAV) (v) :
    (A.euler v).map (starRingEnd ℂ) = A.euler v := by
  exact ToneImpl.map_conj h v

theorem conj_tones (h : A.IsAV) (v j) :
    conj (tones A.euler v j) = tones A.euler v j := by
  exact ToneImpl.conj_tones h v j

theorem proj_one (h : A.IsAV) (D : EulerProduct K) : IsProj A 1 D ↔ D = A.euler := by
  exact ToneImpl.proj_one h D

end OAI.NumberTheory.BirchSwinnertonDyer.BSDSpec.Abelian.Points.IsAV
