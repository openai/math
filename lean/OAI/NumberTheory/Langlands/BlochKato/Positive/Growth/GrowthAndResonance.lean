module

public import OAI.NumberTheory.Langlands.Period.Closure
public import OAI.NumberTheory.Langlands.BlochKato.Positive.Growth.Results
import OAI.NumberTheory.Langlands.BlochKato.Positive.Growth.Inputs
import OAI.NumberTheory.Langlands.BlochKato.Positive.Growth.Resonance
import OAI.NumberTheory.Langlands.BlochKato.WeightClosure
import OAI.ArithmeticGeometry.Langlands.FiltrationClosure
import OAI.NumberTheory.Langlands.WeightMonodromy.AwayFinal
import OAI.NumberTheory.Langlands.GaloisReciprocity.Fwd.ClearPrime
import OAI.NumberTheory.Langlands.WeightMonodromy.LT.AwayFinal
import OAI.NumberTheory.Langlands.PNT.Hecke

/-!
# Growth and resonance

Final statements.
-/

public section
namespace OAI.NumberTheory.Langlands.BlochKato.Positive.Growth

open ArithmeticGeometry.Langlands GaloisReciprocity WeightMonodromy
open scoped Period.Canonical
open scoped LocalWD.Canonical

attribute [local instance]
  geoAPI weightFiltrationTheory
  goodPrimeTheorem awayTheorem

variable {p : ℕ} [Fact p.Prime]

theorem weights_dictionary {X : FRep (QpBar p) (AbsGal ℚ)} (g : X.Geometric) :
    WeightsMatch X := by
  exact match_simple_weights g

/-- pos:thm:growth. -/
theorem pos_growth {f : AbsGal ℚ → QpBar p} (hf : GeoClass f) : Result f := by
  have := PNT.idealTheorem
  have := Fwd.clearPNT LT.smooth_final
  exact assemble inputs hf

/-- Even assuming geometric coefficients only after viewing f as
ℚ̄ₚ-valued. -/
theorem pos_resonance_extended {K : IntermediateField ℚ_[p] (QpBar p)}
    {f : AbsGal ℚ → K} (hf : GeoClass (fun g => (f g : QpBar p))) :
    Resonance K f := by
  exact resonance pos_growth hf

/-- pos:thm:resonance. -/
theorem pos_resonance {K : IntermediateField ℚ_[p] (QpBar p)}
    {f : AbsGal ℚ → K} (hf : GeoClassOver K f) :
    Resonance K f := by
  exact pos_resonance_extended (extend_class hf)

end OAI.NumberTheory.Langlands.BlochKato.Positive.Growth
