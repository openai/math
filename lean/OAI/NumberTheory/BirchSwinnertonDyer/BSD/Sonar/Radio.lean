module

public import OAI.NumberTheory.BirchSwinnertonDyer.Audio
import OAI.NumberTheory.BirchSwinnertonDyer.BSD.Sonar.Wavelength.Wavelength

/-!
# Positive-time explicit formula
-/

@[expose] public section
noncomputable section

namespace OAI.NumberTheory.BirchSwinnertonDyer.BSD.Sonar

open BSDSpec Abelian BSDSpec.Sonar
open Filter Set MeasureTheory
open scoped Topology ContDiff ComplexConjugate

variable {K : Type} [Field K] [NumberField K]

variable {A : Points K} {b : A.Coeff} {D : EulerProduct K} {m : ℂ → ℝ}

theorem explicit_formula : Explicit := by
  exact Wavelength.explicit_formula

theorem radio (ha : A.IsAV) (hd : IsEuler A D) (hm : Marks D m) :
    Radio q (tones D) m := by
  exact Wavelength.radio ha hd hm

theorem radio_proj (ha : A.IsAV) (hb : IsIdempotentElem b)
    (hd : IsProj A b D) (hm : Marks D m) :
    Radio q (tones D) m := by
  exact Wavelength.radio_proj ha hb hd hm

theorem marks_conj (ha : A.IsAV) (hd : IsEuler A D) (hm : Marks D m) (z : ℂ) :
    m (conj z) = m z := by
  exact Wavelength.marks_conj ha hd hm z

lemma exists_marks (ha : A.IsAV) (hd : IsEuler A D) : ∃! m, Marks D m :=
  ((explicit_formula A ha).1.2 D hd).2.1

lemma exists_marks_proj (ha : A.IsAV) (hb : IsIdempotentElem b)
    (hd : IsProj A b D) : ∃! m, Marks D m :=
  (((explicit_formula A ha).2 b hb).2 D hd).2.1

end OAI.NumberTheory.BirchSwinnertonDyer.BSD.Sonar
