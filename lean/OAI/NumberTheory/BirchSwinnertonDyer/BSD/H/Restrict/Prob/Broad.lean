module
public import OAI.NumberTheory.BirchSwinnertonDyer.BSD.P2.Score.Defs
public import Mathlib.Algebra.BigOperators.Expect
public import Mathlib.Probability.Distributions.Gaussian.Real

/-!
# Dyadic spread interface for restriction

A raw (not normalized) Gaussian lift may be refined by any dyadic
number of factors. This predicate is used to pass from the system of
spaces to the probability argument.
-/

@[expose] public noncomputable section

namespace OAI.NumberTheory.BirchSwinnertonDyer.BSD.H.Restrict.Prob

open SharedCat P2 ProbabilityTheory
open scoped BigOperators

variable {X Y : Type*} [CompleteLattice X] [MetricSpace X] [LengthLattice X]
  [CompleteSpace X] [CompleteLattice Y] [MetricSpace Y] [LengthLattice Y] [CompleteSpace Y]

structure Spreads {I : Type*} [Fintype I] (F : (I → Score X) → Score Y) : Prop where
  map_add (f g) : (∀ i, (f i).L2) → (∀ i, (g i).L2) → F (f+g) = F f + F g
  map_scale (f) (t) : (∀ i, (f i).L2) → 0 ≤ t →
    F (fun i => (f i).scale t) = (F f).scale t
  law_gaussian (f) : (∀ i, (f i).L2) →
    (F f).law = gaussianReal 0 (𝔼 i, (f i).inner (f i)).toNNReal

def Broad (G : Score X → Score Y) : Prop :=
  ∀ k : ℕ, ∃ F : (Fin (2^k) → Score X) → Score Y,
    (∀ f : Score X, f.L2 → F (fun _ => f) = G f) ∧ Spreads F

end OAI.NumberTheory.BirchSwinnertonDyer.BSD.H.Restrict.Prob
