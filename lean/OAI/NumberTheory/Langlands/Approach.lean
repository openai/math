module

public import OAI.NumberTheory.Langlands.AR.Defs
public import Mathlib.Topology.MetricSpace.Pseudo.Defs

/-!
# Asymptotic specialization

Compare a family on windows to the specialization of a generic subobject, up to
sublinear distance as the depth increases. We measure this on windows starting
at time zero; in applications, other windows follow using a clock.
-/

@[expose] public section

noncomputable section

namespace OAI.NumberTheory.Langlands

open Filter
open scoped Topology

namespace Win

variable {C : Ac} [Abel C]

/-- A window subobject family. No cutting laws imposed. -/
abbrev Track (X : Win C) := (a b : ℝ) → Sb (X a b)

/-- Sublinear distance. -/
def Close [Measured C] {X : Win C} (p q : Track X) : Prop :=
  Tendsto (fun t : ℝ => (len C).sbDist (p 0 t) (q 0 t) / t) atTop (𝓝 0)

end Win

namespace AR

variable {I : Type} {n : I → ℝ} (R : AR n)

/-- Generic subobject in the rank-distance closure of the finite-degree locus. -/
def Approximable {X : R.C} (U : Sb (R.gen X)) : Prop :=
  ∀ ε : ℝ, 0 < ε → ∃ V : Sb (R.gen X), R.d X V ≠ ⊥ ∧ (len R.G).sbDist U V < ε

/-- Agreement up to sublinear distance on specialization. Explicitly includes
approximability for using uniqueness. -/
structure Approaches (v : I) {X} (U : Sb (R.gen X)) (z : Win.Track (R.win v X)) : Prop where
  approximable : R.Approximable U
  close : Win.Close (R.sp v U) z

end AR

end OAI.NumberTheory.Langlands
