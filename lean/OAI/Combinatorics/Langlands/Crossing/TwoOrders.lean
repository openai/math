module

public import Mathlib.Analysis.SpecialFunctions.Log.Basic
public import Mathlib.Data.Matrix.Mul

/-!
# Two orders with prescribed shift

Interface to P1, `transfer:two`.
-/

@[expose] public section

namespace OAI.Combinatorics.Langlands.Crossing

open Filter Real Topology

/-- Two-orders identity with a catalyst of dimension `m` and inner dimensions `h`, `k`. -/
structure Factors (R : Type*) [CommRing R] (I : Type*) [DecidableEq I] (m h k : ℕ) where
  a : I → Matrix (Fin h) (Fin m) R
  b : I → Matrix (Fin m) (Fin h) R
  a' : I → Matrix (Fin m) (Fin k) R
  b' : I → Matrix (Fin k) (Fin m) R
  identity (i j : I) : b j * a i + a' i * b' j = if i = j then 1 else 0

universe u v

/-- Measurements `transfer:two`. Uniform formulation, with absolute constant `e`.
We quantify the last conclusion eventually as `L → ∞` and `α' → α`, with `z = α' L`,
i.e. along the product filter.

As found in the proof:
* the smallness condition `T ≤ 1` suffices;
* we don't actually use the valuation ring condition;
* we include zero padding as used later.
-/
def TwoOrders : Prop :=
 ∀ (b b' α T : ℝ), |α| ≤ b → b < b' → 0 < T → T ≤ 1 →
 ∃ m : ℝ → ℕ, Tendsto (fun L => log (m L) / L ^ 2) atTop (𝓝 T) ∧
   ∀ᶠ x in (atTop : Filter ℝ) ×ˢ 𝓝 α,
     let L := x.1
     let z := x.2 * L
     let fee := 1 + (b' ^ 2 - α ^ 2) / (2 * T)
     0 < m L ∧ ∃ h k : ℕ, 0 < h ∧ 0 < k ∧ (z = 0 → h = k) ∧
       log h ∈ Set.Icc (log (m L) - z) (log (m L) - z + fee) ∧
       log k ∈ Set.Icc (log (m L) + z) (log (m L) + z + fee) ∧
       ∀ (R : Type u) [CommRing R] (I : Type v) [DecidableEq I] [Fintype I],
         Fintype.card I ≤ exp (b * L) → Nonempty (Factors R I (m L) h k)

end OAI.Combinatorics.Langlands.Crossing
