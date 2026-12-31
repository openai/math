module

public import OAI.NumberTheory.Langlands.ArithmeticIntersections.Sep.Gram
public import OAI.NumberTheory.Langlands.ArithmeticIntersections.Sep.ShuffleAssay
public import OAI.NumberTheory.Langlands.SeamVolume

/-!
# Cost of row projections

For separation/existence (Paper I). The cost charges archimedean log-volume per
base unit, in the limit.
-/

@[expose] public section

noncomputable section
namespace OAI.NumberTheory.Langlands.ArithmeticIntersections.Sep

open Filter
open scoped BigOperators Matrix Classical Topology
set_option autoImplicit false

namespace Assay
variable {F B : Type} [Field F] [NumberField F] (s : Assay F B) {A D : Row s.C}

/-- Cost at scale `K`, in total units. -/
def costAt (p : A.Proj D) (K : ℕ+) : ℝ :=
  archGram (s.ev p.hom K) / ((s.base D.grade K).val * (K.val : ℝ))

/-- Total cost. -/
def cost (U : Ultrafilter ℕ+) (p : A.Proj D) : ℝ :=
  limUnder U.toFilter (s.costAt p)

/-- Cost per unit target dimension. -/
def unitCost (U : Ultrafilter ℕ+) (p : A.Proj D) : ℝ :=
  s.cost U p / D.dim

end Assay
end OAI.NumberTheory.Langlands.ArithmeticIntersections.Sep
