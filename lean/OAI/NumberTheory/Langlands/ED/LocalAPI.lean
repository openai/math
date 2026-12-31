module

public import OAI.NumberTheory.Langlands.ED.Scalar.AmbientSkew
public import OAI.NumberTheory.Langlands.ArithmeticIntersections.Arith.Bundle.Deviation
public import OAI.NumberTheory.Langlands.ArithmeticIntersections.Arith.Full

/-!
# Concentration of slopes and the ambient skew form

These outputs depend on a single ambient arithmetic; no tape needed.
-/

@[expose] public section

noncomputable section

namespace OAI.NumberTheory.Langlands.ED

open ArithmeticIntersections Arith
open Filter Topology

/-- Normalized slope deviation about mean. -/
def spread {R : Arith} (X : R.B) : ℝ :=
  (X : R.Bundle).dAbs (X : R.Bundle).avg / brank X

/-- Asymptotic small-defect hypothesis implies concentration as in
Paper 2, fc:ht:concentration. Scale `σ` postmultiplies all degrees
in the sense of defining the notion of "small".

Requires hypotheses only at the base width and on Gram data for
Gaussian-rational rows. The assumption on diagonal Gram is just
boundedness of scaled quantities; no convergence required. -/
class Concentration [Division] : Prop where
  tendsto_spread
      {I : Type} {l : Filter I} {R : I → Arith} [∀ i, Compatible (R i)]
      {d : Type} [Fintype d]
      (s : ∀ i, Scalar (R i)) (A : ∀ i, Diagram d (R i).B) (σ : I → ℝ)
      (hv : ∀ᶠ i in l, (s i).Valid ∧ (s i).Horizontal (A i) ∧ 0 ≤ σ i)
      (h0 : Tendsto (fun i => σ i * spread (A i 0)) l (𝓝 0))
      (hG : ∀ r : d → GaussRat,
        let x := GaussRat.toComplex ∘ r
        (∃ K : ℝ, ∀ᶠ i in l, σ i * (gram (A i) x x).re ≤ K) ∧
        Tendsto (fun i => σ i * ((gram (A i) x x).re - ‖(s i).vec (A i) x‖^2)) l (𝓝 0))
      (W : Width d) :
    Tendsto (fun i => σ i * spread (A i W)) l (𝓝 0)

/-- Construction of the ambient skew form, compatible with
the second form on horizontal families up to defect. -/
class SkewAPI [Division] : Prop where
  isSkew {R : Arith} [Compatible R] {s : Scalar R} (hs : s.Valid) :
    s.IsSkew s.skew
  error {R : Arith} [Compatible R] {s : Scalar R} (hs : s.Valid)
      {d : Type} [Fintype d] {A : Diagram d R.B} (h : s.Horizontal A)
      (x y : d → ℂ) :
    ‖s.homega A x y - s.omega (s.vec A x) (s.vec A y)‖^2 ≤
      ((gram A x x).re - ‖s.vec A x‖^2) * ((gram A y y).re - ‖s.vec A y‖^2)

end OAI.NumberTheory.Langlands.ED
