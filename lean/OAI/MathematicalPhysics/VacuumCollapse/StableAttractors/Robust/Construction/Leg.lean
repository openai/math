module

public import OAI.MathematicalPhysics.VacuumCollapse.StableAttractors.Wave.TransportPathDefs
public import OAI.MathematicalPhysics.VacuumCollapse.StableAttractors.Accelerate
import OAI.MathematicalPhysics.VacuumCollapse.StableAttractors.Wave.TransportPath

/-!
# Staying tracks

Working hypothesis for a ray in a domain (either direction),
for ray comparison and persistence of decay.
-/

namespace OAI.MathematicalPhysics.VacuumCollapse.StableAttractors.Robust.Construction

set_option autoImplicit false

@[expose] public section
noncomputable section

open Set Wave
open Ray (Phase event)
open scoped Accelerate

variable {ι : Type} [Fintype ι] {D : Set (X 4)} {L : LinearEq ι}

/-- Ray together with the regularity along it, staying in D. -/
structure Leg (D : Set (X 4)) (L : LinearEq ι) (e : Bool) (s t : ℝ) (z : Phase 3) : Prop where
  tr : Track L e s t z
  here : ∀ r ∈ uIcc s t, event r (traj L.prin e s r z) ∈ D

variable {e : Bool} {s t u : ℝ} {z : Phase 3}

namespace Leg

lemma mono (h : Leg D L e s t z) (hu : u ∈ uIcc s t) : Leg D L e s u z :=
  ⟨h.tr.mono hu, fun r hr => h.here r (uIcc_subset_uIcc_left hu hr)⟩

lemma cut (h : Leg D L e s t z) (hu : u ∈ uIcc s t) :
    Leg D L e u t (traj L.prin e s u z) := by
  have g := (h.mono hu).tr
  refine ⟨g.change h.tr, fun r hr => ?_⟩
  replace hr := uIcc_subset_uIcc_right hu hr
  rw [g.toRayPath.traj_change (h.mono hr).tr.toRayPath]
  exact h.here r hr

lemma dil (h : Leg D L e s t z) {a : ℝ} (ha : 0 < a) :
    Leg D L e s t (Ray.dil a z) := by
  refine ⟨h.tr.dil ha, fun r hr => ?_⟩
  rw [(h.mono hr).tr.toRayPath.traj_dil ha]
  exact h.here r hr

end Leg

end
end

end OAI.MathematicalPhysics.VacuumCollapse.StableAttractors.Robust.Construction
