module

public import OAI.NumberTheory.Langlands.RealizationPalette
public import OAI.NumberTheory.Langlands.ArithmeticIntersections.Price.Blocks
public import OAI.NumberTheory.Langlands.ArithmeticIntersections.Price.Cheap
public import OAI.NumberTheory.Langlands.ArithmeticIntersections.Price.Coeff

/-!
# Active tape criteria

Both criteria are for a *single* width; in particular no radix compatibility is
needed. Intended implications for a good palette:

* `IsActive` → exact aperture formulas, and implies `Preprice`.
* `Preprice` → exact heights (Artin energy), hence `Cheap`.

No validity assertions about the category or palette are included.
-/

@[expose] public noncomputable section

namespace OAI.NumberTheory.Langlands.ArithmeticIntersections.Price

variable {R : Arith} {F : GField} (A : Palette R F)

/-- Length of the intersection of the reductions of two slots. -/
def crossLen (X : R.Bundle) (P : Profile F.G → X.Cut)
    (v : FinPlace F) (H : ℝ) (f g : Profile F.G) : ℝ :=
  (A.place v).len (A.sp v 0 H X (P f) ⊓ A.sp v 0 H X (P g)).obj

variable (X : R.Bundle) (r w : ℝ) (P : Profile F.G → X.Cut)

/-- Active tape: ranked slots, strip cost bound and full pair/block tests. -/
structure IsActive : Prop extends IsSlots X r w P where
  cheap : Cheap F X r w P
  apex (v : FinPlace F) :
    PairApex r (logPrime v.p) (coeff v) (Fits w) (crossLen A X P v)
  blocks (v : FinPlace F) :
    BlocksMatch r (logPrime v.p) (coeff v) (Fits w) (crossLen A X P v)

/-- Weaker criterion for pricing: `PairApex` only on small ages, plus
the one-pitch comparisons (which reach arbitrarily far). Only at
unramified places; no pooled tests; weaker strip bound. -/
structure Preprice : Prop extends IsSlots X r w P where
  weakCheap : WeakCheap X r w P
  thin (v : FinPlace F) : v.ramIdx ℚ = 1 → ∀ D : ℝ, 0 < D →
    ∃ M : ℝ, 0 < M ∧ ∀ x,
      PairApex r (logPrime v.p) (coeff v) (FitsThin w x D M) (crossLen A X P v)
  distant (ℓ a b : ℝ) : 0 < ℓ → ℓ ≤ 0.54 → 0 < a → a < b → b * ℓ < w →
    ∃ C : ℝ, ∀ v : FinPlace F, v.ramIdx ℚ = 1 →
      DistantTest r (logPrime v.p) (v.arFrob ℚ) ℓ a b C (crossLen A X P v)

end OAI.NumberTheory.Langlands.ArithmeticIntersections.Price
