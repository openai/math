module
public import OAI.NumberTheory.HeckeWeil.T.Norm.Mass

/-!
# Exact price with height obstruction
-/

@[expose] public noncomputable section

namespace OAI.NumberTheory.HeckeWeil.T

open OAI.NumberTheory.Transcendence Tensor Arith
open Filter
open scoped Classical

variable {E K : Type} [NormedAddCommGroup E] [InnerProductSpace ℝ E]
  [FiniteDimensional ℝ E] [Field K] [NumberField K]

/-- What we'll need of our exact price: subadditivity in placement and
the height obstruction. The latter: if, given an integral tensor, its
powers are approximated on finitely many places (including archimedean)
by tensors saving a fixed positive price per copy, the approximation
errors can't have negative log-height rate. -/
structure Anchor (H : ExactPrice E K) : Prop where
  subadd {I X : Type} [Finite X] (L : Layout I X) (T : X → K) (f g : I → E) :
    H.real (L.map (f + g)) T ≤ H.real (L.map f) T + H.real (L.map g) T
  height (k : ∀ v : Place K, Coeff v) {t : ℝ} (ht : 0 < t)
    {X : Type} [Finite X] (L : Layout E X) {T : X → K}
    (nz : T ≠ 0) (hi : ∀ x, IsIntegral ℤ (T x))
    (s : Finset (Place K)) (hs : ∀ σ, Place.inf σ ∈ s)
    (b : Place K → ℝ) {δ : ℝ} (pos : 0 < δ)
    (h : ∃ᶠ n : ℕ in atTop, ∀ v ∈ s, ∃ Z,
      H.val (L.pow n) Z ≤ ↑(n * (H.real L T - δ)) ∧
      ((k v).tariff ht).mass ((k v).emb ∘ (tpow T n - Z)) ≤ ↑(n * b v)) :
    0 ≤ ∑ v ∈ s, v.weight * b v

end OAI.NumberTheory.HeckeWeil.T
