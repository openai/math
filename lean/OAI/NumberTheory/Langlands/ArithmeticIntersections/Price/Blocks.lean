module

public import OAI.NumberTheory.Langlands.ArithmeticIntersections.Price.Pair

/-!
# Matching blocks of labels

A strengthening of `MultiMatch` also giving the cluster subset rule of
`mixed:sector`.
-/

@[expose] public section

noncomputable section

namespace OAI.NumberTheory.Langlands.ArithmeticIntersections.Price

variable {G : Type} [Group G] [TopologicalSpace G] [MeasurableSpace G] [BorelSpace G]
  [Finite G] [DiscreteTopology G]

/-- Union of pools, indexed by a set of representatives. -/
def pools (S : Subgroup G) (A : Finset G) : Set G :=
  ⋃ g ∈ A, pool S g

/-- A nonempty, non-redundant choice of pools. -/
def PoolReps (S : Subgroup G) (A : Finset G) : Prop :=
  A.Nonempty ∧ ∀ g ∈ A, ∀ h ∈ A, g ∈ pool S h → g = h

/-- Depth inclusion between pooled blocks at a common contact lower bound.
Identical pooled legs need not be compared (regard contact as infinite).
Only the excess of total thicknesses `b * |B| - a * |A|` matters.

We formulate without pool-representative invariance as a prerequisite:
in intended applications pooled contacts between distinct pooled legs *are*
independent of the representatives, and we require the rule for all choices. -/
def BlocksMatch (r L : ℝ) (c : ℤ → G → G → ℝ)
    (ok : Profile G → Prop) (m : ℝ → Profile G → Profile G → ℝ) : Prop :=
  ∀ (S : Subgroup G) (x ℓ : ℝ) (A B : Finset G) (j : ℤ) (a b k : ℝ),
    0 < ℓ → ℓ ≤ L → PoolReps S A → PoolReps S B →
    (∀ g ∈ A, ∀ h ∈ B,
      (j ≠ 0 ∨ g ∉ pool S h) → k ≤ poolCoeff c S j g h) →
    0 ≤ a → 0 ≤ b → a * A.card ≤ b * B.card →
    MatchTest r ok m (Profile.colored x (x + ℓ) (pools S A) a)
      (Profile.colored (x + j * L) (x + j * L + ℓ) (pools S B) b)
      ((b * B.card - a * A.card) * (Real.exp x * k))

lemma BlocksMatch.multiMatch {r L : ℝ} {c : ℤ → G → G → ℝ} {ok m}
    (h : BlocksMatch r L c ok m) : MultiMatch r L c ok m := by
  intro S x ℓ g g' j a b hl hL _ ha hab
  simpa [pools] using h S x ℓ {g} {g'} j a b (poolCoeff c S j g g') hl hL
    (by simp [PoolReps]) (by simp [PoolReps]) (by simp) ha (ha.trans hab) (by simpa)

end OAI.NumberTheory.Langlands.ArithmeticIntersections.Price
