module

public import OAI.MathematicalPhysics.VacuumCollapse.SmoothBranching.ManMetric
public import OAI.MathematicalPhysics.VacuumCollapse.SmoothBranching.ManRadius

/-!
# Isometry of chambers

This specifies which maps are to be excluded for IV.C, to distinguish
exteriors with boundary *without* a marking of that boundary.
-/

@[expose] public section

namespace OAI.MathematicalPhysics.VacuumCollapse.Stabilization.IsoChamber

set_option autoImplicit false
noncomputable section

open SmoothBranching
open Set Filter
open scoped ContDiff Topology

def cylinder (r : ℝ) : Set (V 4) := {x | rad (sp x) ≤ r}
def rim (r : ℝ) : Set (V 4) := {x | rad (sp x) = r}

/-- A map of chambers with boundary, pulling back one metric to another.
Maps are written with extensions, required to be C² near the chamber. -/
structure Preserves (r : ℝ) (g h : V 4 → Mat 4 4) (f : V 4 → V 4) : Prop where
  maps : MapsTo f (cylinder r) (cylinder r)
  edge : MapsTo f (rim r) (rim r)
  regular : ∀ x ∈ cylinder r, ContDiffAt ℝ 2 f x
  pulls : EqOn (Coord.pullback f h) g (cylinder r)

/-- Isometry pair. -/
structure Pair (r : ℝ) (g h : V 4 → Mat 4 4) (f l : V 4 → V 4) : Prop where
  fwd : Preserves r g h f
  bwd : Preserves r h g l
  roundtrip : InvOn f l (cylinder r) (cylinder r)

/-- Isometric as spacetimes with (unmarked) boundary.
Both metrics here are physical; no echo compatibility is imposed. -/
def Isometric (r : ℝ) (g h : V 4 → Mat 4 4) : Prop :=
  ∃ f l, Pair r g h f l

end

end OAI.MathematicalPhysics.VacuumCollapse.Stabilization.IsoChamber
