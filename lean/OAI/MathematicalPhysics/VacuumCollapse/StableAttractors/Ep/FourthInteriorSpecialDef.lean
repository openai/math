module

public import OAI.MathematicalPhysics.VacuumCollapse.StableAttractors.Ep.FourthInteriorCore
public import OAI.MathematicalPhysics.VacuumCollapse.StableAttractors.FourthInteriorSlots
public import OAI.MathematicalPhysics.VacuumCollapse.StableAttractors.Ep.FourthEnginePeelDefs
public import OAI.MathematicalPhysics.VacuumCollapse.StableAttractors.Ep.FourthEngineCrossDefs
public import OAI.MathematicalPhysics.VacuumCollapse.StableAttractors.Ep.FourthPathRadius

/-!
# Special nominal estimates in the interior (EAssign, EHits)

These go with basic two-sided inversion (`Interior.Core`). For broadly
supported sources, the expensive part of the response is peeled. For sources
positioned so that we can save some of the propagation cost, we can in fact
save it in the mixed problem too (the 'dual' parametrix).

Proved in Interior.Special.
-/

namespace OAI.MathematicalPhysics.VacuumCollapse.StableAttractors.Ep

set_option autoImplicit false

@[expose] public section
noncomputable section

open ER

variable [Epoch]

/-- Source saving condition: we're placed to incur loss around d·b. -/
def EntrySave (d : ℝ) (f : ℋ TenF) : Prop :=
  (Located Clear f ∧ ∀ i, NoEntry d (fun y => f y i)) ∨
  Located (NearBend d (4 * bendRadius)) f

/-- Source with slot forcing as its acceleration. -/
structure SlotState (c : ℝ) (u : ℋ XState) : Prop where
  h : Slot 0 c u.h
  F : engineV.frame.Bd c u.F
  M : engineV.scale.Bd c u.M

/-- Peel, savings and mixed estimates. -/
structure Special : Prop where
  /-- After peeling (see Engine.PeelDefs) we are left with a short cost. -/
  peel {c : ℝ} {f : ℋ XState} :
    engineV.Band root 0.0501 c f →
    ∃ g : ℋ TenF, (∀ i, Peeled bendRadius (fun y => g y i)) ∧
      engineV.Band root 0.051 (c + 1.045 * b) (respond f - State.field g)

  save {x d c : ℝ} {f : ℋ TenF} :
    x ∈ Set.Icc eps0 0.055 → d ∈ Set.Icc 0 1.3 →
    EntrySave d f → (workV 20).Band root x c f →
    engineV.Band root x (c + (d + 0.0009) * b) (respond (State.field f))

  /-- Here there are *two* responses involving f (itself, then crossed
  with a slot response), but the d penalty is incurred only once. -/
  mixed {x d c e : ℝ} {f : ℋ TenF} {u : ℋ XState} :
    x ∈ Set.Icc eps0 0.055 → d ∈ Set.Icc 0 1.3 →
    EntrySave d f → (workV 20).Band root x c f → SlotState e u →
    engineV.Band root x (c + e + (d + 0.0018) * b)
      (respond (crossState (respond u) (respond (State.field f))))

  slot {c : ℝ} {u : ℋ XState} :
    SlotState c u →
    engineV.Band root eps0 (c + 0.04) (respond u)

  /-- Slot response has low cap on clear interior, up to high accuracy. -/
  slow {c : ℝ} {u : ℋ XState} :
    SlotState c u →
    ∃ g : ℋ TenF,
      ((workV 20).restrict ClearIn).Cap a g ∧
      (workV 20).Band root eps0 (c - 10 * b) ((respond u).h - g)

  pair {c e : ℝ} {u v : ℋ XState} :
    SlotState c u → SlotState e v →
    engineV.Band root eps0 (c + e + 0.05)
      (respond (crossState (respond u) (respond v)))

end
end

end OAI.MathematicalPhysics.VacuumCollapse.StableAttractors.Ep
