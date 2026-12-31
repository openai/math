module

public import OAI.Analysis.Calculus.JetBounds.Definition
public import Mathlib.Tactic.FunProp

/-! # Local Gevrey regularity

We use order 2 unless otherwise specified. These predicates are essentially
`ContDiffAt` with the index fixed and a positive local radius.
-/

open OAI.Analysis.Calculus.JetBounds

namespace OAI.Analysis.Calculus

@[expose] public noncomputable section

open Filter Set
open scoped Topology ContDiff

namespace Gevrey

variable {E F : Type*} [NormedAddCommGroup E] [NormedSpace ℝ E]
  [NormedAddCommGroup F] [NormedSpace ℝ F]

/-- Gevrey-2 in a neighborhood of a point. -/
@[fun_prop] def GevreyAt (f : E → F) (x : E) : Prop :=
  ∃ r, 0 < r ∧ ∃ A, ∀ᶠ y in 𝓝 x, ∀ k, JetBoundAt k 2 r f y A

/-- Gevrey-2 on a neighborhood of a set. -/
def GevreyOn (f : E → F) (s : Set E) : Prop :=
  ∀ x ∈ s, GevreyAt f x

/-- Locally Gevrey-2 everywhere. -/
def LocallyGevrey (f : E → F) : Prop :=
  ∀ x, GevreyAt f x

end Gevrey

end

end OAI.Analysis.Calculus
