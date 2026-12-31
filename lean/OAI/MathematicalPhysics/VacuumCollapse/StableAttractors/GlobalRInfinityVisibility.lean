module

public import OAI.MathematicalPhysics.VacuumCollapse.StableAttractors.GlobalRInfinityScri
public import OAI.MathematicalPhysics.VacuumCollapse.StableAttractors.ST.GeoCausalDef
public import OAI.MathematicalPhysics.VacuumCollapse.StableAttractors.ST.GeoGeodesicDef

/-!
# Visibility at infinity

Definitions for A, items 1, 3, 6.
-/

namespace OAI.MathematicalPhysics.VacuumCollapse.StableAttractors

set_option autoImplicit false

@[expose] public section
noncomputable section

open Set Filter Topology

namespace NullBoundary

variable {S : ST} (B : NullBoundary S)

/-- Reach by causal signal. We allow segments on the boundary following generators.
This description is in terms of the final collar: follow a causal path in S
to some interior point of the collar, then a causal path in the collar. -/
def Arrives (p : S) (q : B.collar) : Prop :=
  q ∈ B.edge ∧ ∃ z ∈ B.inner, S.Le p (B.place z) ∧ B.collar.Le z q

/-- Reach ℐ by timelike signal. -/
def VisibleFrom (p : S) : Prop :=
  ∃ q ∈ B.edge, ∃ z ∈ B.inner, S.Lt p (B.place z) ∧ B.collar.Lt z q

/-- There is an (affine-)complete light ray with this endpoint on ℐ. -/
def Photon (p : S) (q : B.collar) : Prop :=
  q ∈ B.edge ∧ ∃ x v, S.Geodesic x v (Ici 0) ∧ x 0 = p ∧
    (∀ t ≥ 0, S.Lightlike (x t) (v t)) ∧
    ∃ z, Tendsto z atTop (𝓝 q) ∧ ∀ᶠ t in atTop, z t ∈ B.inner ∧ B.place (z t) = x t

end NullBoundary

namespace Scri

variable {S : ST} (B : Scri S)

/-- The infinity and visibility clauses. `ev p τ` means an emitter event at interior
time τ. First arrival from every emitter event on every generator is realized by light;
all arrivals, in particular first arrivals, tend to the last cut uniformly over all
generators and emitters. -/
structure Visible (ev : S → ℝ → Prop) : Prop where
  good : B.Good
  noTrap : S.NoTrap
  signal : ∀ p ∈ S.pts, B.boundary.VisibleFrom p
  first : ∀ p τ, ev p τ → ∀ n ∈ shell 3,
    ∃ t, IsLeast {s | s < 0 ∧ B.boundary.Arrives p (B.line n s)} t ∧
      B.boundary.Photon p (B.line n t)
  final : ∀ ε > 0, ∃ L, ∀ p τ, ev p τ → L ≤ τ →
    ∀ n ∈ shell 3, ∀ t < 0, B.boundary.Arrives p (B.line n t) → -ε < t

/-- Continuation of ℐ across its last cut and of spacetime across a final portion of
Cauchy horizon: the strip of horizon ending in that cut. A single event outside S
receives timelike signals from every emitter event and has timelike access to infinity. -/
def Beyond (ev : S → ℝ → Prop) (base : Set S) (T : ST) (incl : S → T) : Prop :=
  ∃ d place, B.Continues incl d place ∧
    (∀ x ∈ (B.enlarged d place).inner, len (X.tail x) = 1 →
      place x ∈ T.HorizonPlus (incl '' base)) ∧
    ∃ q ∈ T.pts \ (incl '' S.pts),
      (B.enlarged d place).VisibleFrom q ∧ ∀ p τ, ev p τ → T.Lt (incl p) q

end Scri

end
end

end OAI.MathematicalPhysics.VacuumCollapse.StableAttractors
