module

public import OAI.NumberTheory.Langlands.ArithmeticIntersections.KernelSource.Cage

/-!
# Actual torsion leakage

Sometimes raw leakage bounds are useful (in place of the more flexible debt).
-/

@[expose] public section
noncomputable section

namespace OAI.NumberTheory.Langlands.ArithmeticIntersections.KernelSource

open Arith Filter
open scoped Ac

variable {R : Arith} {G : Type} [TopologicalSpace G] [MeasurableSpace G]
  (k : KernelSource R G) {X : R.C}

/-- Raw leakage, mainly used when S has full rank. -/
def shortfall (w : ℝ) (f : Profile G) (S : Sb X) (U : Sb ((k.T w).obj ⊗ₒ X)) : ℝ :=
  R.deg (U ⊔ k.cage w f S).obj - R.deg (k.cage w f S).obj

/-- Total projection to slot. -/
def load (w : ℝ) (f : Profile G) (U : Sb ((k.T w).obj ⊗ₒ X)) :
    Sb ((k.slot w f).obj ⊗ₒ X) :=
  (k.slotProj w f ▷ₐ X).push U

variable [Group G] [IsTopologicalGroup G] [CompactSpace G] [BorelSpace G]

/-- Shortfall at most o(mass). Does not include neutrality or rank conditions.
For full-rank constraints and neutral source this implies Obs. -/
def Fine (l : Filter (Profile G)) (w : ℝ)
    (S : Sb X) (U : Sb ((k.T w).obj ⊗ₒ X)) : Prop :=
  ∀ ε > (0 : ℝ), ∀ᶠ f in l, k.shortfall w f S U ≤ f.mass * ε

end OAI.NumberTheory.Langlands.ArithmeticIntersections.KernelSource
