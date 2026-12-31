module

public import OAI.MathematicalPhysics.VacuumCollapse.BlackHoleFormation.Joint.RecutAPI
public import OAI.MathematicalPhysics.VacuumCollapse.BlackHoleFormation.Joint.PreserveAPI
public import OAI.MathematicalPhysics.VacuumCollapse.SmoothBranching.CausalVariationAPI

/-!
# Inputs to the main comparison construction
-/

@[expose] public section

namespace OAI.MathematicalPhysics.VacuumCollapse.BlackHoleFormation.Joint

set_option autoImplicit false
noncomputable section

open Set Filter Topology
open scoped ContDiff

open SmoothBranching

/-- All marking-independent properties we want on an *open set*
before the final, local insertions. -/
def Prototype (X : Region) (D : Set X.M) : Prop :=
  Preserve.Payload X D ∧ X.g.PastComplete X.U ∧ X.g.NoOuterTrapSet X.U

/-- Also get black hole *formation* on the pilot: fully visible past
of the initial slice (including the slice), yet there are strictly
black points. -/
def Mission.Formation (X : Mission) : Prop :=
  ∃ a : Account X, a.Visible ∧ X.before ⊆ a.vis ∧ (X.U \ closure a.vis).Nonempty

/-- An open set exhibiting formation. -/
def FormationOpen : Prop :=
  ∃ U : Set AF, IsOpen U ∧ U.Nonempty ∧ ∀ p ∈ U, ∃ X : Mission,
    X.Valid ∧ X.data = p.d ∧ X.g.PastComplete X.U ∧ X.Formation

/-- A successful insertion-free start. See `Recut.Pilot`. -/
class Seed : Prop where
  pilot : ∀ A : ℝ, Recut.Pilot Prototype A
  formation : FormationOpen

/-- Change the energy of a successful post-recut datum. -/
class Prescribe : Prop where
  zoom {A : ℝ} {p : AF} : Recut.Post Prototype A p →
    ∀ {E : ℝ}, 0 < E → ∃ q, Recut.Post Prototype A q ∧ q.m = E

end

end OAI.MathematicalPhysics.VacuumCollapse.BlackHoleFormation.Joint
