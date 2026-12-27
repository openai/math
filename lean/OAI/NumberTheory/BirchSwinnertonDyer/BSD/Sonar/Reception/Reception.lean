module

public import OAI.NumberTheory.BirchSwinnertonDyer.BSD.Sonar.Radio
public import OAI.NumberTheory.BirchSwinnertonDyer.BSDSpec.Abelian.Arithmetic
import OAI.NumberTheory.BirchSwinnertonDyer.BSDSpec.Track.Right
import OAI.NumberTheory.BirchSwinnertonDyer.BSDSpec.P5.Spec
import OAI.NumberTheory.BirchSwinnertonDyer.BSD.Sonar.Wavelength.Wavelength


@[expose] public section
noncomputable section

namespace OAI.NumberTheory.BirchSwinnertonDyer.BSD.Sonar

open BSDSpec Abelian BSDSpec.Sonar
open Filter Set MeasureTheory
open scoped Topology ContDiff ComplexConjugate

variable {K : Type} [Field K] [NumberField K]
variable {ι : Type}

namespace Reception

variable {A : Points K} {b : A.Coeff} {D : EulerProduct K} {m : ℂ → ℝ}

open BSDSpec.Track in
private lemma left {d : ℕ} (hd : Eligible D d) (hm : Marks D m) (z : ℂ)
    (hz : m z ≠ 0) : z.re ≤ 0 := by
  obtain ⟨v,m',hp,-,hm'⟩ := Wavelength.marked hd
  obtain rfl := hm.unique hm'
  exact not_lt.mp fun h => hz (rightGrowth.support (factorization.starts hd).2.2 hp z h)

theorem beacon (ha : A.IsAV) (hd : IsEuler A D) (hm : Marks D m) :
    Beacon q (tones D) m := by
  exact ⟨radio ha hd hm, left (.av A D ha hd) hm⟩

theorem beacon_proj (ha : A.IsAV) (hb : IsIdempotentElem b)
    (hd : IsProj A b D) (hm : Marks D m) :
    Beacon q (tones D) m := by
  obtain ⟨_,he⟩ := Track.Eligible.of_proj ha hb hd
  exact ⟨radio_proj ha hb hd hm, left he hm⟩

theorem marks_zero (ha : A.IsAV) (hd : IsEuler A D) (hm : Marks D m) :
    m 0 = A.rank := by
  obtain ⟨ok,h⟩ := BSDSpec.P5.absolute_thm.1 K A ha
  obtain ⟨X⟩ := ok.data
  obtain ⟨_,m',Q,hs⟩ := (h X D hd).spectrum
  have hm' : Marks D m' :=
    ⟨Q, hs.extends_derivative.1, hs.extends_derivative.2, hs.residue⟩
  rw [hm.unique hm']
  exact hs.center.1

end Reception

end OAI.NumberTheory.BirchSwinnertonDyer.BSD.Sonar
