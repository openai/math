module

public import OAI.NumberTheory.BirchSwinnertonDyer.BSDSpec.Trace.Moment.Moment
public import OAI.NumberTheory.BirchSwinnertonDyer.BV
import OAI.NumberTheory.BirchSwinnertonDyer.BSDSpec.Trace.Moment.Edges

/-!
# Prime diagonal estimate
-/

public section

noncomputable section

namespace OAI.NumberTheory.BirchSwinnertonDyer.BSDSpec.Trace.Moment

open Abelian Sonar MeasureTheory Filter
open scoped Topology ComplexConjugate

variable {K : Type} [Field K] [NumberField K]

theorem diagonal (A B : Points K) (e : A.Coeff) (f : B.Coeff) (D E : EulerProduct K)
    (hA : A.IsAV) (hB : B.IsAV) (he : IsIdempotentElem e) (hf : IsIdempotentElem f)
    (hD : IsProj A e D) (hE : IsProj B f E) :
    ∃ η > (0 : ℝ), ∃ C > (0 : ℝ), ∀ a : ℝ, 1 ≤ a → ∀ w : ℝ → ℂ,
      HasCompactSupport w → Function.support w ⊆ Set.Ici a →
      ∀ V : ℝ, VariationBound w Set.univ V →
        ‖(∑ᶠ v : FinitePrime K, atom q (tones D) (v,0) * conj (atom q (tones E) (v,0))
              * w (Real.log (q v)))
          - (A.corner B e f : ℂ) * (∫ t : ℝ, (t : ℂ) * w t)‖ ≤ C * Real.exp (-η * a) * V := by
  exact diagonal_proof A B e f D E hA hB he hf hD hE

end OAI.NumberTheory.BirchSwinnertonDyer.BSDSpec.Trace.Moment
