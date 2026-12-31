module

public import Mathlib.Analysis.InnerProductSpace.Harmonic.Basic
public import Mathlib.Analysis.Calculus.Gradient.Basic

/-!
# Harmonic gradient jets

We record the ordinary spatial derivatives from order zero through d,
including the value of the field. The product norm takes the maximum
of their multilinear operator norms.
-/

namespace OAI.Analysis.Harmonic

@[expose] public noncomputable section

/-- Taylor jets of vector fields at the origin in m dimensions. -/
abbrev FieldJet (m d : ℕ) := (i : Fin (d + 1)) →
  ContinuousMultilinearMap ℝ (fun _ : Fin i => EuclideanSpace ℝ (Fin m))
    (EuclideanSpace ℝ (Fin m))

/-- Take the first d derivatives together with the value. -/
def fieldJet {m : ℕ} (d : ℕ) (v : EuclideanSpace ℝ (Fin m) → EuclideanSpace ℝ (Fin m)) :
    FieldJet m d :=
  fun i => iteratedFDeriv ℝ i v 0

/-- Such a jet comes from some harmonic potential near the origin. -/
inductive IsHarmonicGradientJet {m d : ℕ} (j : FieldJet m d) : Prop
  | of_potential (φ : EuclideanSpace ℝ (Fin m) → ℝ) (harmonic : InnerProductSpace.HarmonicAt φ 0)
      (represents : fieldJet d (gradient φ) = j)

end

end OAI.Analysis.Harmonic
