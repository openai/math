module

public import OAI.NumberTheory.Langlands.ArithmeticIntersections.Arith.CellAPI
public import OAI.NumberTheory.Langlands.ArithmeticIntersections.Arith.Full

/-!
# Static product formula for colored calls

P1 measurements:D:pf after opposition. The ceiling-bound formulation:
if one has ceiling bounds at the measured places (and optionally generically),
then one has a corresponding ceiling bound generically with slope flags added.
-/

@[expose] public section

noncomputable section

namespace OAI.NumberTheory.Langlands.ArithmeticIntersections.Arith

open MeasureTheory
open scoped Ac

class PFAPI (R : Arith) [Compatible R] [SlopeTensor R] : Prop where
  formula
    {V : Type} [AddCommGroup V] [Module ℝ V]
    {X Y : R.Bundle} {F G}
    (hF : X.Canvas (V := V) F) (hG : Y.Canvas (V := V) G)
    {f : Mor X.gen Y.gen} {D}
    (budget : X.Budget Y f D)
    {ι : Type} [Fintype ι] (v : ι → R.Place) [∀ i, (v i).Central]
    (coprime : Pairwise fun i j => (v i).Coprime (v j))
    {a : ι → ℝ} (split : ∀ i, D.Split (v i) (a i))
    {Ω : ι → Type} [∀ i, MeasurableSpace (Ω i)]
    {μ : ∀ i, Measure (Ω i)} {eval : ∀ i, Ω i → (v i).Eval}
    (mp : ∀ i, MeasurePreserving (eval i) (μ i) (v i).law)
    {t : ∀ i, Ω i → ℝ} (hint : ∀ i, Integrable (t i) (μ i))
    {r g : ℝ} (hr : 0 < r) (hg : 0 ≤ g)
    {z₀ : V} {z : ι → V} {t₀ : ℝ}
    (gen : 0 < g → f.ScoreCost (F z₀) (G z₀) t₀)
    (loc : ∀ i, ∀ᵐ ω ∂μ i,
      (v i).cellCall (eval i ω) X Y (F (z i)) (G (z i))
        (Rendering.showArrow (v i).atL X Y f) (t i ω) = 0) :
    let z' := g • z₀ + r • ∑ i, (v i).weight • z i
    let c := D.deg - ∑ i, (v i).weight * a i
    f.ScoreCost (F z' + X.hn.scale r) (G z' + Y.hn.scale r)
      (g * t₀ + r * (c + ∑ i, (v i).weight * ∫ ω, t i ω ∂μ i))

end OAI.NumberTheory.Langlands.ArithmeticIntersections.Arith
