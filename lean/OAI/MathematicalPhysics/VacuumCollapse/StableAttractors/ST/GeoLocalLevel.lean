module
public import OAI.MathematicalPhysics.VacuumCollapse.StableAttractors.GeoSTBasic
public import OAI.MathematicalPhysics.VacuumCollapse.StableAttractors.GeoLocalHL

/-!
# Spacetime regularity

[V] A6.3. An atlas realizing the stated regularity: in fact we
ask that *all* compatible level charts have the transition
regularity. Compatibility here refers only to the underlying
classical atlas (`C^41` charts for a `C^40` metric).
-/

namespace OAI.MathematicalPhysics.VacuumCollapse.StableAttractors.ST

set_option autoImplicit false

@[expose] public section

/-- A compatible chart in which the metric has local `H^J`
regularity (`J = ⊤`: smooth). -/
structure LevelChart (S : ST) (J : ℕ∞) (c : Chart 4 S) : Prop where
  chart : S.toAtlas.IsChart 41 c
  open_box : IsOpen c.box
  reg : ∀ x ∈ c.box, HLAt J (c.metric S.g) x

/-- Existence of level chart around a point. -/
def LevelAt (S : ST) (J : ℕ∞) (p : S) : Prop :=
  ∃ c, S.LevelChart J c ∧ p ∈ c.dom

/-- Regularity of level `J`. -/
structure Level (S : ST) (J : ℕ∞) : Prop where
  cover : ∀ p ∈ S.pts, S.LevelAt J p
  transition : ∀ ⦃c b : Chart 4 S⦄, S.LevelChart J c → S.LevelChart J b →
    ∀ p ∈ c.dom, p ∈ b.dom →
      HLAt (J+1) (b.coord ∘ c.pt) (c.coord p)

end

end OAI.MathematicalPhysics.VacuumCollapse.StableAttractors.ST
