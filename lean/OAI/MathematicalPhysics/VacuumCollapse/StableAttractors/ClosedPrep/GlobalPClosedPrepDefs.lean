module

public import OAI.MathematicalPhysics.VacuumCollapse.StableAttractors.CData.GeoData
public import OAI.MathematicalPhysics.VacuumCollapse.StableAttractors.AFData.GlobalPAFPrepDefs

/-!
# Placing local data on a closed manifold (manuscript, simultaneous preparation)
-/

@[expose] public section
noncomputable section

namespace OAI.MathematicalPhysics.VacuumCollapse.StableAttractors.ClosedPrep

set_option autoImplicit false

open Filter Topology

/-- Data in the given chart and length units. Here `c` is the local length scale. -/
def rescale {P : Type} (e : Chart 3 P) (c : ℝ) (d : CData P) : CData (X 3) :=
  ((c⁻¹ ^ 2) • e.metric d.1, c⁻¹ • e.metric d.2)

/-- Requirements on the data in a unit ball. -/
structure MatchBall (J : ℕ) (lam ε : ℝ) (refData d : CData (X 3)) : Prop where
  pos : ∀ x ∈ AFData.ball 1, ∀ᶠ y in 𝓝 x, (d.1 y).PosDef
  symm : ∀ x ∈ AFData.ball 1, ∀ᶠ y in 𝓝 x, (d.2 y).Symm
  hreg : HOn J d.1 (AFData.ball 1)
  kreg : HOn (J - 1) d.2 (AFData.ball 1)
  hlocal : ∀ x ∈ AFData.ball 1, HAt J d.1 x
  klocal : ∀ x ∈ AFData.ball 1, HAt (J - 1) d.2 x
  constraints : ∀ x ∈ AFData.ball 1, ∀ᶠ y in 𝓝 x, ConstraintsAt lam d.1 d.2 y
  close : hNorm J (d.1 - refData.1) (AFData.ball 1) +
    hNorm (J - 1) (d.2 - refData.2) (AFData.ball 1) < ε

end OAI.MathematicalPhysics.VacuumCollapse.StableAttractors.ClosedPrep
