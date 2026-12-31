module

public import OAI.NumberTheory.Langlands.ArithmeticIntersections.Sensors.Bridge
public import OAI.NumberTheory.Langlands.ArithmeticIntersections.BX.Physical.PhysSlot
public import OAI.NumberTheory.Langlands.Valid

/-!
# Using QueryTheorem in the prescribed physical system
-/

@[expose] public section
noncomputable section
namespace OAI.NumberTheory.Langlands.ArithmeticIntersections.Sensors
open EN Arith Real _root_.Filter _root_.Topology

structure Application : Prop where
  sun : HaveSun
  physical [HaveSun] (F : GField) : ∃ K, ∀ (B : Base) [B.Valid] (T : PlaceTower)
    (P : BX.Physical B T), P.Valid →
    let W := sectorWorld F B (P.skyAt 1)
    Standard W ∧ ∃ Q : Query W, Q.Good K

theorem QueryTheorem.application (q : QueryTheorem) (sun : HaveSun) : Application where
  sun := sun
  physical F := by
    obtain ⟨K,k⟩ := q F
    refine ⟨K, fun B _ T P h => ?_⟩
    have : (P.liftAt 1).Good := h.liftAt 1
    have : (P.skyAt 1).Blue := (P.liftAt 1).blue
    have m := h.screenAt 1
    exact ⟨standard F m.rate_eq, k B _ T _ m⟩

end OAI.NumberTheory.Langlands.ArithmeticIntersections.Sensors
