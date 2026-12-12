module

public import OAI.NumberTheory.ExtendedRiemannHypothesis.Price.ProductFormula
public import OAI.NumberTheory.Transcendence.Arith.Gauge.NF

/-!
# Price input to §§11–12 (paper §9)

Two properties of *one* price.
-/

@[expose] public section

namespace OAI.NumberTheory.ABC.HeightPrice

open OAI.NumberTheory.Transcendence Tensor Arith
open OAI.NumberTheory.ExtendedRiemannHypothesis Real

variable {K : Type} [Field K] [NumberField K]

/-- Variant of `prices:menu`, with the size assumptions in terms of given
entry bounds. Simplified (weaker) dependence of price toll on the saving
fraction; no need to assume the family of decompositions is finite. -/
def Menu (H : ColdPrice K) : Prop :=
  ∀ {X : Type} [Finite X] {s : Finset Plane} {L : Layout Plane X} {T : X → K}
    {ζ h p : ℝ} {a : Place K → ℝ},
    s.Nonempty → L.supp ⊆ s →
    0 < ζ → ζ ≤ 1 → 16 ≤ ζ * h → log (Nat.card X) ≤ ζ * h / 8 →
    Gauge.Light a →
    Gauge.mean a ≤ -ζ * h / 2 →
    (∀ (v : Place K) x, v.abv (T x) ≤ exp (Gauge.arch v (10 * h))) →
    (∀ (v : Place K), ∃ Y, H.val L Y ≤ ↑p ∧ ∀ x, v.abv ((T - Y) x) ≤ exp (a v)) →
    H.val L T ≤ ↑(p + (Flat.width s + 1) * 300 / ζ)

/-- Price input. Every number field is allowed. -/
def HasPrice : Prop :=
  ∀ (K : Type) [Field K] [NumberField K],
    ∃ H : ColdPrice K, Menu H ∧ H.ProductFormulaAt (RingHom.id K)

end OAI.NumberTheory.ABC.HeightPrice
