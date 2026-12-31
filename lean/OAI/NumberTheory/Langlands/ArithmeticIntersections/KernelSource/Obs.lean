module

public import OAI.NumberTheory.Langlands.ArithmeticIntersections.KernelSource
public import OAI.NumberTheory.Langlands.ArithmeticIntersections.Arith.ArithNeutral
public import OAI.NumberTheory.Langlands.Sb.BoxPlus
public import OAI.NumberTheory.Langlands.ArithmeticIntersections.Arith.Owes

/-!
# Observations certified by negligible debt

For use in the evaluation estimate for negative cohomology (P2).
Also used directly in some later arguments.
-/

@[expose] public section

noncomputable section

namespace OAI.NumberTheory.Langlands.ArithmeticIntersections.KernelSource

open Arith Filter
open scoped Ac

variable {G : Type} [TopologicalSpace G] [MeasurableSpace G] [BorelSpace G]
  [Group G] [IsTopologicalGroup G] [CompactSpace G]
variable {R : Arith} (k : KernelSource R G)

/-- The constraint at profile f on tape observations: evaluate into the
quotient slot (for the saturation of the kernel) and land in S. -/
def cage (w : ℝ) (f : Profile G) {X : R.C} (S : Sb X) : Sb ((k.T w).obj ⊗ₒ X) :=
  ((k.T w).sat (k.ker w f)).boxPlus S

/-- `U` is an observation at width w for the target subobject S.
Generally we use l tending to a focus at w. -/
structure Obs (l : Filter (Profile G)) (w : ℝ) {X : R.C}
    (S : Sb X) (U : Sb ((k.T w).obj ⊗ₒ X)) : Prop where
  tape : (k.T w).Neutral
  ambient : NeutralObj X
  neutral : NeutralObj U.obj
  owes : ∀ ε > (0 : ℝ), ∀ᶠ f in l, R.Owes f.moment U (k.cage w f S) (f.mass * ε)

end OAI.NumberTheory.Langlands.ArithmeticIntersections.KernelSource
