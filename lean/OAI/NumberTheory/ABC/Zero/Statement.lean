module

public import OAI.NumberTheory.ABC.Witt.Defs
public import Mathlib.FieldTheory.Perfect
public import Mathlib.Order.Filter.AtTopBot.Basic

/-!
# High-index projection statements

The lemma on projection of points of high index (paper §3, `wit:zero`).
We use integer `A`, `δ = 1` and perfect field of characteristic `p`.
`BadBound` is the univariate consequence needed for the construction
of the probes. No algebraic closure is needed here.

For proofs see `ABC.Zero.Main`.
-/

@[expose] public section

namespace OAI.NumberTheory.ABC.Zero

open OAI.NumberTheory.ABC.Witt Filter

/-- Cost of a single-variable slot elimination. -/
def jump (a : ℕ) := (a + 1) * a

/-- Cost of reducing the level by one on `b` variables. -/
def rise (b a : ℕ) := 2 * (b + 1) * jump^[b] a

/-- Projection of the locus of points of high Witt index lies in the
zero set of a nonzero polynomial of bounded degree on the bases. -/
def Projection : Prop :=
  ∀ (s : ℕ) [NeZero s] (σ : Type) [Fintype σ] (A : ℕ),
    ∀ᶠ p : ℕ in atTop, ∀ [Fact p.Prime] {K : Type}
      [Field K] [CharP K p] [PerfectRing K p] (f : WP σ s K),
      f ≠ 0 → Deg (wt p) (A * (p : ℝ) ^ (s - 1)) f →
        ∃ g : MvPolynomial σ K, g ≠ 0 ∧
          g.totalDegree ≤ (rise (Fintype.card σ))^[s - 1] A ∧
          ∀ z : σ → W p s K, Low (wt p) ((p : ℝ) ^ (s - 1)) (shift z f) →
            MvPolynomial.eval (fun i => (z i).slot 0) g = 0

/-- Bounded exceptional bases for a single Witt variable. -/
def BadBound : Prop :=
  ∀ (s : ℕ) [NeZero s] (A : ℕ),
    ∀ᶠ p : ℕ in atTop, ∀ [Fact p.Prime] {K : Type}
      [Field K] [CharP K p] [PerfectRing K p] (f : WP Unit s K),
      f ≠ 0 → Deg (wt p) (A * (p : ℝ) ^ (s - 1)) f →
        ∃ S : Finset K, S.card ≤ (8 * A) ^ (2 ^ s) ∧
          ∀ z : Unit → W p s K, Low (wt p) ((p : ℝ) ^ (s - 1)) (shift z f) →
            (z ()).slot 0 ∈ S

end OAI.NumberTheory.ABC.Zero
