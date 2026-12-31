module
public import OAI.MathematicalPhysics.VacuumCollapse.StableAttractors.Ep.FourthEngineClearDefs
public import OAI.MathematicalPhysics.VacuumCollapse.StableAttractors.Ep.FourthEngineCrossDefs
public import OAI.MathematicalPhysics.VacuumCollapse.StableAttractors.Ep.FourthInteriorNominal
public import OAI.MathematicalPhysics.VacuumCollapse.StableAttractors.FourthInteriorSlots
public import OAI.MathematicalPhysics.VacuumCollapse.StableAttractors.Region.FourthMacroParams

/-!
# The slot resolver on the wedge

EResolver.1, ECouple.
We do this on the whole axis, given a growth weight. No linear
choices: for mixed response we ensure compatibility between our
chosen first responses.

All prices are upper bounds (larger worse). Level 50 wedge in Eulerian
coordinates; derivatives inclusive of the axis.
This module sets units and imports other vocabulary; see `Resolver`
for the theorem.
-/

namespace OAI.MathematicalPhysics.VacuumCollapse.StableAttractors.Ep.Resolver

set_option autoImplicit false

@[expose] public section
noncomputable section

open ER Fourth.I

variable [Epoch]

/-- Slot data at unit price. -/
structure Input (γ : ℋ ℝ) (y : ℋ XState) : Prop where
  accel : Slot γ 0 y.h
  jump : (streamV γ).Bd 0 y.F
  scale : (streamV γ).Bd 0 y.M

/-- More general source sending an additional slow field. -/
def Wide (γ : ℋ ℝ) (y : ℋ XState) : Prop :=
  ∃ f : ℋ TenF, (globalV γ).Band 0 slowCut 0 f ∧
    Input γ (y - State.field f)

/-- Response x to source y. Accuracy through high powers, not negligible. -/
structure Reply (γ : ℋ ℝ) (c : ℝ) (x y : ℋ XState) : Prop where
  band : (wedS 50 γ).Band root (2*p) c x
  error : (wedS 50 γ).Band root (2*p) (-50 * theta) (nominal x - y)

end
end

end OAI.MathematicalPhysics.VacuumCollapse.StableAttractors.Ep.Resolver
