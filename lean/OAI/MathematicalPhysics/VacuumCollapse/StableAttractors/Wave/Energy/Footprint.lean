module

public import OAI.MathematicalPhysics.VacuumCollapse.StableAttractors.ST.GeoCausalDef
public import OAI.MathematicalPhysics.VacuumCollapse.StableAttractors.Wave.Energy.Window

/-!
# Compact causal footprint for local wave arguments
-/

@[expose] public section
noncomputable section

namespace OAI.MathematicalPhysics.VacuumCollapse.StableAttractors.Wave.Energy

set_option autoImplicit false

open Set Filter
open scoped Topology

/--
A compact set K in a regular temporal coordinate chart, through which the equation
can be used on U, with characteristic cones contained in the ambient ones. See
`NoExit` for the application to a particular endpoint x.
-/
structure Footprint (S : Set (X 4)) (g : X 4 → Mat 4) (a b : ℝ)
    (K U : Set (X 4)) (p : X 4 → WP) : Prop where
  reg : (ST.coord S g).Regular 1
  compact : IsCompact K
  chart : K ⊆ S
  sub : U ⊆ K
  slab : U ⊆ Wave.slab (Icc a b)
  open_rel : ∀ x ∈ U, U ∈ 𝓝[Wave.slab (Icc a b)] x
  cone : ∀ x ∈ U, ∀ v, Future (p x).metric dtCov v → Future (g x) dtCov v

/-- The causal past of x in K stays in U. -/
def NoExit (S : Set (X 4)) (g : X 4 → Mat 4) (K U : Set (X 4)) (x : X 4) : Prop :=
  x ∈ K ∧ ∀ y, (ST.coord S g).LeIn K y x → y ∈ U

end OAI.MathematicalPhysics.VacuumCollapse.StableAttractors.Wave.Energy
