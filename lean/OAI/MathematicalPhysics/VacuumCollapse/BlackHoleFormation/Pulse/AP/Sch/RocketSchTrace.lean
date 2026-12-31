module

public import OAI.MathematicalPhysics.VacuumCollapse.BlackHoleFormation.Pulse.AP.Sch.RocketSchExact
public import OAI.MathematicalPhysics.VacuumCollapse.BlackHoleFormation.Pulse.AP.Scri.Trace
import OAI.MathematicalPhysics.VacuumCollapse.BlackHoleFormation.Pulse.AP.Scri.Trace.Constraints
import OAI.MathematicalPhysics.VacuumCollapse.BlackHoleFormation.Pulse.AP.CR
import all Mathlib.Basic.Complex.Basic

/-!
# Scri trace of the stationary model

Check the pointwise prescription `Scri.emit` against the explicit state
at zero depth. The integrated form `Scri.broadcast`, hence also charge
transport, follows automatically since we solve the equations.
-/

namespace OAI.MathematicalPhysics.VacuumCollapse.BlackHoleFormation.Pulse.AP.Sch

set_option autoImplicit false
public section
noncomputable section

open scoped ComplexConjugate SmoothBranching.FastInstances SmoothBranching.FastInstances.Normed

section Pay
open SmoothBranching
open scoped CR

variable {a : V 3} {u : Q} (m : ℝ)

attribute [local irreducible] dyad n mass dotProduct

theorem emit (a : V 3) (v : ℝ) (u : Q) :
    Scri.emit 1 (tilt a) 0 (v, u) (bill a m u) = state a m ((v, 0), u) := by
  simp only [Scri.emit, Scri.weyl0_zero, Scri.weyl1_zero, Scri.weyl2_zero,
    Scri.dz_zero, Scri.dot_zero]
  apring

theorem broadcast (ha : Pos a) (hu : u ≠ 0) (v₀ v : ℝ) :
    Scri.broadcast 1 (tilt a) 0 v₀ (bill a m) (v, u) = state a m ((v, 0), u) := by
  refine (Scri.Trace.recover_broadcast (s := state a m) (p := (v, u)) ?_ hu ?_ ?_).symm
  · exact { Scri.live_level_zero _ with
      cdL := fun _ => contDiffAt_const
      pos := fun {t} _ z hz => ha.lapse (p := ((t, 0), z)) hz }
  · intro q _ hq
    have f := fullAt ha m (p := Scri.here q) hq
    have h : Scri.Encodes 1 (tilt a) 0 q (state a m (Scri.here q)) :=
      ⟨_, (emit m a _ _).symm⟩
    exact ⟨cd_state contDiffAt_const contDiffAt_const contDiffAt_id ha hq,
      ⟨f.good, fun i j _ _ => f.curv i j, f.b, congrFun h.gauge.dyad 0⟩, h⟩
  · intro z _
    change _ = Scri.unemit _ _ _ _ (state a m ((v₀, 0), z))
    rw [← emit, Scri.unemit_emit]

theorem pay (ha : Pos a) (hu : u ≠ 0) (v₀ v : ℝ) :
    Scri.pay 1 (tilt a) 0 v₀ (bill a m) (v, u) = bill a m u := by
  have h := broadcast m ha hu v₀ v
  rw [Scri.broadcast, ← emit] at h
  exact Function.LeftInverse.injective (Scri.unemit_emit _ _ _ _) h

end Pay

theorem broadcast_rest (m : ℝ) {u : Q} (hu : u ≠ 0) (v₀ v : ℝ) :
    Scri.broadcast 1 Scri.level 0 v₀ (fun _ => (m, 0, 0)) (v, u) = rest m 0 := by
  simpa only [show bill 0 m = _ from funext (bill_zero m), state_zero, tilt_zero]
    using broadcast m pos_zero hu v₀ v

end
end

end OAI.MathematicalPhysics.VacuumCollapse.BlackHoleFormation.Pulse.AP.Sch
