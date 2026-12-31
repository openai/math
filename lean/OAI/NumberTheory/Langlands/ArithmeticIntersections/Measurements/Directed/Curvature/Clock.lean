module

public import OAI.NumberTheory.Langlands.ArithmeticIntersections.Measurements.Directed.Curvature.Bin
public import OAI.NumberTheory.Langlands.ArithmeticIntersections.Measurements.Directed.Curvature.Bound
public import Mathlib.LinearAlgebra.Matrix.Rank
public import Mathlib.Probability.Distributions.Gaussian.Real

/-!
# Clock hypotheses for curvature

See Paper 1, D:curve. We ask for a stack price bound on a concrete finite-index family
of matrices (`Bin`). Slot and tag types are flexible to ease matching batches.
-/

@[expose] public section
noncomputable section

namespace OAI.NumberTheory.Langlands.ArithmeticIntersections.Measurements.Directed.Curvature

open Filter ProbabilityTheory
open scoped NNReal

/-- Relative rank bound (normalization by dimension). -/
def RankLE {X : Type} [Finite X] (z : Matrix X X ℚ) (u : ℝ) : Prop :=
  letI := Fintype.ofFinite X
  (z.rank : ℝ) ≤ Fintype.card X * u

abbrev Idle {ι : Type} (d : ι → Type) (b n : ℕ) (i : ι) := Fin (n ^ 2 - b * n) → d i

/-- Clock inputs. `small z c` means the sequence of matrices `z` has log size at most `c`
in the clock limit, between the charged wires of the application.
The tail field links rank approximation by small matrices to the charge-motion variance.
-/
structure ClockHyp {ι I : Type} {d : ι → Type} [Finite ι] [∀ i, Finite (d i)]
    (g : RatGate d) (l : Ultrafilter I) (n : I → ℕ)
    (J : I → Type) (S T : ℕ → I → Type)
    [∀ i, Finite (J i)]
    (small : ((i : I) → CellMat d (J i)) → ℝ → Prop)
    (v : ℝ≥0) (w e : ℝ) : Prop where
  tendsto : Tendsto n l atTop
  card_J : ∀ᶠ i in (l : Filter I), Nat.card (J i) = (n i) ^ 2
  card_S : ∀ b, ∀ᶠ i in (l : Filter I), Nat.card (S b i) = b * n i
  card_T : ∀ k, ∀ᶠ i in (l : Filter I), Nat.card (T k i) = 2 ^ (k * n i)
  mono : ∀ {z c d}, small z c → c ≤ d → small z d
  add : ∀ {x y c}, small x c → small y c → small (x + y) c
  zero : ∀ c, small 0 c
  stack : ∀ b k z,
    (∀ᶠ i in (l : Filter I), Bin g (S b i) (Idle d b (n i)) (T k i) (z i)) →
    small z (b * e + w * (k * Real.log 2))
  tail : ∀ z c (u : ℝ), small z c →
    (∀ᶠ i in (l : Filter I), RankLE (powers g - z i) u) →
    (gaussianReal 0 v).real (Set.Ioi c) ≤ u

/-- Quantitative curvature bound from clocks. -/
def CurveTheorem : Prop :=
  ∀ {ι I : Type} {d : ι → Type} [Finite ι] [∀ i, Finite (d i)]
    [Nonempty ι] [∀ i, Nonempty (d i)] {g : RatGate d} {l : Ultrafilter I} {n : I → ℕ}
    {J : I → Type} {S T : ℕ → I → Type}
    [∀ i, Finite (J i)] [∀ b i, Finite (S b i)] [∀ k i, Finite (T k i)]
    {small} {v : ℝ≥0} {w e : ℝ},
    ClockHyp g l n J S T small v w e → involution g → 0 < w → Bound v w e

end OAI.NumberTheory.Langlands.ArithmeticIntersections.Measurements.Directed.Curvature
