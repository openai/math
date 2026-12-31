module

public import Mathlib.Algebra.Order.Algebra
public import Mathlib.Analysis.Normed.Group.Basic
public import Mathlib.Data.EReal.Operations
public import Mathlib.Topology.Algebra.InfiniteSum.Order
public import Mathlib.Topology.MetricSpace.Bounded
public import Mathlib.Analysis.SpecialFunctions.Log.Basic
public import Mathlib.Analysis.Normed.Module.Seminorm.Basic

/-!
# Cube extraction: interface

Used to simplify P5 `detec:alternatives` and the width obstruction.
-/

@[expose] public section

noncomputable section

namespace OAI.NumberTheory.Langlands.ArithmeticShtukas.Detect.Extract

open Filter

def sign (b : Bool) : ℝ := if b then 1 else -1

variable {G E : Type*} [NormedAddCommGroup E] [NormedSpace ℝ E]

/-- A reservoir of good weights stable under (one step of) smoothing. Here
`T` models translation, `l` a length on the group, `W` the good weights. -/
structure Reservoir (T : G → E → E) (l : G → ℝ) (W : Set E) where
  layer : ℕ → Set E
  subset : ∀ n, layer n ⊆ W
  common : ∃ x, ∀ n, x ∈ layer n
  nonneg : ∀ g, 0 ≤ l g
  step : ∃ C : ℝ, 0 < C ∧
    ∀ p : Seminorm ℝ E, Continuous p → (∀ g x, p (T g x) = p x) →
    ∀ (n : ℕ) (x : E), x ∈ layer (n + 1) → ∃ y ∈ layer n,
      ∀ g, p (T g y - y) ≤ C * (n + 1 : ℝ)^2 * l g * p x

/-- Symmetry and boundedness hypotheses on a finite family of differences
of readings. The seminorm of an array measures the level (mass-norm)
of the **sum** of the differences with those weights. -/
structure Family (T : G → E → E) (W : Set E) (C : ℝ)
    {I : Type} [DecidableEq I] (q : Seminorm ℝ (I → E)) : Prop where
  symm : ∀ (σ : Equiv.Perm I) (b : I → Bool) (c : I → ℝ) (x : E),
    q (fun i => (sign (b i) * c (σ i)) • x) = q (fun i => c i • x)
  unit : ∀ x ∈ W, ∀ i : I, q (Pi.single i x) ∈ Set.Icc 1 C
  isom : ∀ (c : I → ℝ) (g : G) (x : E), q (fun i => c i • T g x) = q (fun i => c i • x)
  cont : ∀ c : I → ℝ, Continuous (fun x : E => q (fun i => c i • x))

/-- An `n`-good cube. The representative `c` is a unit reading; all
vertex readings are in its signed permutation orbit. Individual axial
readings are tiny relative to the log of the dimension (and the planned
row count). -/
def HasCube (T : G → E → E) (l : G → ℝ) (W : Set E)
    {I : Type} (q : Seminorm ℝ (I → E)) (D n : ℕ) : Prop :=
  ∃ y ∈ W, ∃ c : I → ℝ, q (fun i => c i • y) = 1 ∧
    (∀ g, q (fun i => c i • (T g y - y)) ≤ (n : ℝ)^4 * l g) ∧
    ∃ (J : Type) (_ : Fintype J) (a : J → I → ℝ),
      (∀ b : J → Bool, ∃ (σ : Equiv.Perm I) (s : I → Bool),
        ∀ i, ∑ j : J, sign (b j) * a j i = sign (s i) * c (σ i)) ∧
      ∀ j, (2:ℝ)^(D*n) * (1 + Real.log (Fintype.card J + 1 : ℝ)) * q (fun i => a j i • y) ≤ 1

abbrev Bits (d : ℕ) := Fin d → Bool

end OAI.NumberTheory.Langlands.ArithmeticShtukas.Detect.Extract
