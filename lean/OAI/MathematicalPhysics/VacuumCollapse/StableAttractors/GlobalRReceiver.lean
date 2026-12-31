module

public import OAI.MathematicalPhysics.VacuumCollapse.StableAttractors.GlobalRLaunch
public import OAI.MathematicalPhysics.VacuumCollapse.StableAttractors.GlobalRPatch
public import OAI.MathematicalPhysics.VacuumCollapse.StableAttractors.ST.GeoGeodesicDef

/-!
# Reception of emitter signals

Definitions for Theorem A item 4 and Theorem C.
-/

namespace OAI.MathematicalPhysics.VacuumCollapse.StableAttractors

set_option autoImplicit false

@[expose] public section
noncomputable section

open Set Filter Topology

/-- The observer with specified launch stays in `region` for the duration of its
fall in S. All sufficiently late emitter events (uniformly, using the interior
clock) send light to that observer, by rays lying entirely within `region`. -/
structure ST.Receives (S : ST) (region : Set S) (ev : S → ℝ → Prop) (u : S.TanPt) : Prop where
  stays : MapsTo (S.shoot u.base u.vec) (S.times u.base u.vec ∩ Ici 0) region
  signal : ∃ L, ∀ p τ, L ≤ τ → ev p τ →
    ∃ t ∈ S.times u.base u.vec, 0 < t ∧
      ∃ x v, S.Geodesic x v (Icc 0 1) ∧
        (∀ s ∈ Icc 0 1, S.Lightlike (x s) (v s) ∧ x s ∈ region) ∧
        x 0 = p ∧ x 1 = S.shoot u.base u.vec t

/-- Forward shooting in S in this patch has finite lifetime and approaches a horizon
point of the patch in its coordinates. -/
def CollapsePatch.Last {S : ST} (P : CollapsePatch S) (u : S.TanPt) : Prop :=
  ∃ t > 0, S.times u.base u.vec ∩ Ici 0 = Ico 0 t ∧
    ∃ x : X 4, 0 ≤ x 0 ∧ EarlySlab.t x < 0.46 ∧ P.early.gap x = 0 ∧
      ∃ y, Tendsto y (𝓝[<] t) (𝓝 x) ∧
        ∀ s ∈ Ico 0 t, y s ∈ P.domain ∧ P.place (y s) = S.shoot u.base u.vec s

end
end

end OAI.MathematicalPhysics.VacuumCollapse.StableAttractors
