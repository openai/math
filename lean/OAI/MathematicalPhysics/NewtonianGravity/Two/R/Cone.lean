module

public import OAI.MathematicalPhysics.NewtonianGravity.Center

@[expose] public section
noncomputable section

namespace OAI.MathematicalPhysics.NewtonianGravity.Two.R

open Filter
open scoped Topology

/-- An open set containing a truncated cone. -/
def IsCone (C : Set Pair) : Prop :=
  IsOpen C ∧ ∃ v : Pair, v ≠ 0 ∧ ∀ᶠ z in (𝓝[>] (0 : ℝ)) ×ˢ 𝓝 v, z.1 • z.2 ∈ C

/-- Accessibility conclusion, for a relation allowing chains of regular passages.

Here `j` is the spin; `a` is a scale going to zero, much larger than `j` but still
small like a positive power of `j`. We assume a limiting scaled center `w`.
Then some open cone is locally accessible, for all sufficiently small spins
(in the given filter):

* from the spin-scale ball, exactly;
* from our specified center `a • x`, to within arbitrary powers of `j`.
-/
def Access (rel : ℝ → Pair → Pair → Prop) : Prop :=
  ∀ {ι : Type} {l : Filter ι} (j a : ι → ℝ) (x : ι → Pair) (w : Pair) (d : ℕ),
    Tendsto a l (𝓝 0) → (∀ᶠ i in l, 0 < a i ∧ a i ^ d ≤ j i) →
    Tendsto (fun i => j i / a i) l (𝓝 0) → Tendsto x l (𝓝 w) → w ≠ 0 →
    ∃ C, IsCone C ∧ ∃ K > (0 : ℝ), ∀ y ∈ C, ∀ N : ℕ, ∀ᶠ p in l ×ˢ 𝓝 y,
      (∃ v, ‖v‖ < K * j p.1 ∧ rel (j p.1) v p.2) ∧
      (∃ z, dist z p.2 < j p.1 ^ N ∧ rel (j p.1) (a p.1 • x p.1) z)

end OAI.MathematicalPhysics.NewtonianGravity.Two.R
