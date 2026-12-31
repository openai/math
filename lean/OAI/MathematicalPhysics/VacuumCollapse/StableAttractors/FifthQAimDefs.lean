module

public import OAI.MathematicalPhysics.VacuumCollapse.StableAttractors.Fifth.ScreenAim
public import OAI.MathematicalPhysics.VacuumCollapse.StableAttractors.Ep.ThirdTunePrint
public import OAI.MathematicalPhysics.VacuumCollapse.StableAttractors.Fifth.SenseSpots

/-!
# Probe launches

Launch parameters. For validity (`aimQ_valid`) see `Q.API`.
-/

@[expose] public section
noncomputable section

namespace OAI.MathematicalPhysics.VacuumCollapse.StableAttractors

set_option autoImplicit false

namespace Fifth.Probe

variable [Epoch]

def trip : Probe → Bool
  | .triple .. => true
  | .edge .. => false

/-- Pair selection for loom of spot zero. Nondefault only for triples. -/
def pair : Probe → Fin 3
  | .triple i _ => i
  | .edge .. => 0

end Fifth.Probe

namespace Ep

open Fifth

variable [Epoch]

/-- Relative launch time. -/
def timeQ (prev : Bool) : ℝ := if prev then -Δ else 0

lemma timeQ_range (prev : Bool) : -Δ ≤ timeQ prev ∧ timeQ prev ≤ 0 := by
  cases prev <;> simp [timeQ, Δ_pos.le]

/-- A triple probe uses a triple now; other launches use doubles.
Previous double of a triple probe will have zero payload. -/
def aimQ [Cur] (P : Probe) (prev : Bool) : Aim where
  tint := .Q
  trip := P.trip && !prev
  z := (probeRay P (timeQ prev)).1
  ξ := (probeRay P (timeQ prev)).2
  loom i := .early (if i = 0 then P.pair else 0)
  u i := P.u prev i K.val
  uv := P.offset

end Ep

end OAI.MathematicalPhysics.VacuumCollapse.StableAttractors
