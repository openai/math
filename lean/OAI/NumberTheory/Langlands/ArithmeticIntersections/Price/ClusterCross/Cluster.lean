module

public import OAI.NumberTheory.Langlands.ArithmeticIntersections.Price.Coeff
public import OAI.NumberTheory.Langlands.ArithmeticIntersections.Box
public import Mathlib.Data.Set.Card

/-!
# A depth criterion for colored boxes

If `ClusterCross v j B C s t D`, expect inclusion through depth D at v, from
the B reduction (colors s) to the C reduction (colors t). Emitter orientation
(dually: crossing map from C to B). Allows empty source or nonpositive depth.
-/

@[expose] public section

namespace OAI.NumberTheory.Langlands.ArithmeticIntersections.Price

variable {K : Type} [Field K] [NumberField K] [IsGalois ℚ K] {L : ℝ}

/-- Crossing criterion by total thicknesses and minimum cross-contact.

Positive depth requires matching within one inertia cluster (unless the
source is empty). If the only cross-pair is a leg with itself there is no
limit on depth.
-/
structure ClusterCross (v : FinPlace K) (j : ℤ) (B C : Box L) (s t : Set Gal(K/ℚ))
    (D : ℝ) : Prop where
  band : B.band.shift (j * logPrime v.p) ≤ C.band
  thinner : B.age * s.ncard ≤ C.age * t.ncard
  depth : ∀ g ∈ s, ∀ h ∈ t, (j ≠ 0 ∨ g ≠ h) →
    D ≤ (C.age * t.ncard - B.age * s.ncard) * (B.band.lower * coeff v j g h)

end OAI.NumberTheory.Langlands.ArithmeticIntersections.Price
