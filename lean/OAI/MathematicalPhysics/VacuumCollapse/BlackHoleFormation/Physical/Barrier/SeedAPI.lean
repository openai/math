module

public import OAI.MathematicalPhysics.VacuumCollapse.BlackHoleFormation.Physical.Barrier.LocalAPI
public import OAI.MathematicalPhysics.VacuumCollapse.BlackHoleFormation.Physical.Deck
public import OAI.MathematicalPhysics.VacuumCollapse.BlackHoleFormation.Physical.Restore

/-!
# Starting the no-trap argument

A hypothetical trap near birth gives a compact hidden set with the local
weak-trapping property and touching the seam. Use the Scri obstruction for
two regions: retained and full strictly late. This proves the trap must be
hidden (already yields the pre-birth result) and must touch the early region.
Add a path from the trapped set to the seam.
-/

namespace OAI.MathematicalPhysics.VacuumCollapse.BlackHoleFormation.Physical.Barrier

set_option autoImplicit false

@[expose] public section
noncomputable section

open Set Filter Topology
open scoped Matrix ContDiff

open SmoothBranching

variable (S : Scene)

structure Seed (K : Set S.N) : Prop where
  sub : K ⊆ S.R
  seam : (K ∩ S.G).Nonempty
  compact : IsCompact K
  weak : Weak S.g K
  dark : ∀ x ∈ K, ∀ y ∈ S.D ∩ S.scri, ¬ S.h.Chron S.A x y

/-- Early CH rulings lead to edge points at the seam. -/
structure CHReach : Prop where
  nonempty : (S.CH ∩ S.G).Nonempty
  reaches : ∀ x ∈ S.CH, ∃ y ∈ closure (S.G ∩ S.R) ∩ S.G, S.h.Causal S.A x y

/-- Suitable auxiliary late region. -/
structure Late : Prop where
  closed : ∀ K ⊆ S.L, IsCompact K →
    closure (S.h.future S.L K) ∩ S.L ⊆ S.h.future S.L K
  ricci : ∀ x ∈ (S.L \ S.E) ∩ S.W, S.N.ricci S.g.mat x = 0
  escapes : ∀ x ∈ S.R, x ∉ S.E → ∃ y ∈ S.scri, S.h.Chron S.A x y

class SeedAPI : Prop where
  dark {S : Scene} {f : News} {p : Place S.N} {d : Deck S} {P : Mfd 2} {i : P → p.M} :
    S.Restored p f → d.Ok → p.g.WeakTrap univ P i → range i ⊆ p.e '' S.R →
    ∀ x ∈ S.R, p.e x ∈ range i → ∀ y ∈ S.D ∩ S.scri, ¬ S.h.Chron S.A x y
  early {S : Scene} {f : News} {p : Place S.N} {d : Deck S} :
    S.Restored p f → d.Ok → p.e '' S.R = univ →
    (∀ x ∈ S.R, ∃ y ∈ S.D ∩ S.scri, S.h.Chron S.A x y) →
    p.g.NoWeakTrap univ
  seed {S : Scene} {f : News} {p : Place S.N} {d : Deck S} :
    S.Restored p f → d.Ok → p.e '' S.R = univ → CHReach S → Late S →
    ¬ p.g.NoWeakTrap univ → ∃ K, Seed S K

end
end

end OAI.MathematicalPhysics.VacuumCollapse.BlackHoleFormation.Physical.Barrier
