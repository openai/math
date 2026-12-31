module

public import OAI.NumberTheory.Langlands.ArithmeticIntersections.ArithBasic
public import OAI.NumberTheory.Langlands.RectangularProfile

/-!
# Profile slots

Rank/join part of the active tape interface (P1, `price:rank`). Parameter
`r : ℝ` is the rank multiplier (typically 1); `w : ℝ` is width. Both can be
zero for convenience in assemblies. We work on actual profiles: the
properties imply a.e. invariance by rank.
-/

@[expose] public section

namespace OAI.NumberTheory.Langlands.ArithmeticIntersections.Price

open Arith

variable {R : Arith}
  {G : Type} [Group G] [TopologicalSpace G] [IsTopologicalGroup G]
  [CompactSpace G] [MeasurableSpace G] [BorelSpace G]

/-- Neutral bundle with slot cuts of MDS rank. -/
structure IsSlots (X : R.Bundle) (r w : ℝ) (P : Profile G → X.Cut) : Prop where
  neutral : X.Neutral
  rank : X.rank = r * w
  mult_nonneg : 0 ≤ r
  width_nonneg : 0 ≤ w
  slot_rank (f) : R.rank (P f).obj = r * min w f.mass
  slot_sup (f g) : P (f ⊔ g) = P f ⊔ P g

lemma IsSlots.mono {X : R.Bundle} {r w : ℝ} {P : Profile G → X.Cut}
    (h : IsSlots X r w P) : Monotone P :=
  fun _ _ hle => sup_eq_right.mp (by rw [← h.slot_sup, sup_eq_right.mpr hle])

variable [Finite G] [DiscreteTopology G]

/-- Strip bound at fixed length, single color. Uniform in position & label. -/
def StripBound (X : R.Bundle) (r w : ℝ) (P : Profile G → X.Cut) (ℓ C : ℝ) : Prop :=
  ∀ (x c : ℝ) (g : G), 0 < c → c * ℓ < w →
    let f := Profile.colored x (x + ℓ) {g} c;
    -X.d (P f) ≤ ((r * f.moment * (w + c * C) : ℝ) : EReal)

/-- Preliminary strip bound with implicit constant (`price:strip`, single color). -/
def WeakCheap (X : R.Bundle) (r w : ℝ) (P : Profile G → X.Cut) : Prop :=
  ∀ ℓ, 0 < ℓ → ℓ ≤ 0.54 → ∃ C, StripBound X r w P ℓ C

end OAI.NumberTheory.Langlands.ArithmeticIntersections.Price
