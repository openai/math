module

public import OAI.MathematicalPhysics.VacuumCollapse.SmoothBranching.ADS.Seed.APITackle
public import OAI.MathematicalPhysics.VacuumCollapse.SmoothBranching.ADS.Seed.APIFill

/-!
# From probe to peel: the edits

Reference cap pipeline (cf. ADS probe). We take a probe family `q`.
Given the prepared comparison solutions on an early part of the slab,
the goal is to produce global solutions by actually inserting the comparisons
in limited sectors. We use successively narrower transition zones.

Contract `EditAPI`: get a `Sortie`, comprising

* a comparison `f` for the hard-wave stage; and
* the actual solution `w` up to splicing and launching.

These come with quantitative estimates and exact agreements,
as well as continuity in the probe parameter.
-/

namespace OAI.MathematicalPhysics.VacuumCollapse.SmoothBranching.ADS.Seed

set_option autoImplicit false

@[expose] public section

open Ultra CEFE

class EditAPI [Request] [Design] [Scene] : Prop where
  edit {P : Type} [TopologicalSpace P] [CompactSpace P] [FirstCountableTopology P] [Nonempty P]
      {D : Deck} {b : Pattern} {k boost K A} {q : Hy (P → V 4 → Raw)} :
    D.Good → Pattern.Basic D b → Bolt b.W →
    Warm D b boost → Stock D b k K → Purlin D K A →
    Scout D b q → ∃ f w, Sortie D b k boost K A q f w

end

end OAI.MathematicalPhysics.VacuumCollapse.SmoothBranching.ADS.Seed
