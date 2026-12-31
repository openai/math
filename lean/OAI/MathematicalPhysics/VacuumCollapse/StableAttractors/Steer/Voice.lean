module

public import OAI.MathematicalPhysics.VacuumCollapse.StableAttractors.Source.Canonical
public import OAI.MathematicalPhysics.VacuumCollapse.StableAttractors.Station.SecondStationGood
public import OAI.MathematicalPhysics.VacuumCollapse.StableAttractors.Source.Config.SecondReady
import OAI.MathematicalPhysics.VacuumCollapse.StableAttractors.Source.Stability -- internal
import OAI.MathematicalPhysics.VacuumCollapse.StableAttractors.Station.Good.SecondStationAPI -- internal
import OAI.MathematicalPhysics.VacuumCollapse.StableAttractors.SecondAugMist -- internal
import OAI.MathematicalPhysics.VacuumCollapse.StableAttractors.ER.SixthChannelsLaw -- internal
import OAI.MathematicalPhysics.VacuumCollapse.StableAttractors.ER.Ports -- internal
import OAI.MathematicalPhysics.VacuumCollapse.StableAttractors.SecondAugMeasures

-- internal

/-!
# Voice damping and base data at a station

At a good station the voice block is damped. Used for steering the slots:
the voice slots (all but the frame) then have no twist obstructions of
their own.
-/

public section

namespace OAI.MathematicalPhysics.VacuumCollapse.StableAttractors.Steer.Voice

set_option autoImplicit false

open scoped Source.Config

open Cyl ER Aug Source

variable {c : Config} [c.Ready] {s : Station c} (h : s.Good)
include h

theorem periodic_base : Cyl.Periodic s.orbit.par.base.data s.L := /-impl-/ by
  have e := (h.host.settings.periodic.base 1).data.shift_eq
  rw [Int.cast_one, one_mul] at e
  exact congrFun e

theorem base_reg : COn ⊤ s.orbit.par.base.data (tube 1) := /-impl-/
  fun _ hx => Ports.base_data h.host.settings.base hx

theorem voiceStable : VoiceStable s.orbit.par.base s.orbit.g s.v s.frame := /-impl-/ by
  have small : tube 0.35 ⊆ tube 1 := fun _ hx =>
    show Cyl.rad _ ≤ 1 from le_trans hx (show (0.35 : ℝ) ≤ 1 by norm_num)
  have low : (c.arity : ℕ∞)+3 ≤ mid c := by budget c []
  have med : Medium (c.arity+3) s.orbit.par.base s.orbit.g s.L :=
    ⟨h.pos, h.solves.periodic.g, periodic_base h, fun _ hx => h.temporal_inner (small hx),
     fun _ hx => (h.inner _ (small hx)).lower low,
     fun _ hx => (base_reg h _ (small hx)).lower le_top⟩
  obtain ⟨n, hn, hp, hd⟩ := h.bg.damp .inner
  refine med.voiceStable (fun x hx => (hn x (small hx)).lower le_top) hp h.source
    ⟨h.frame_periodic, h.frame_valid, h.frame_ode⟩ (fun t => ?_)
  have m := h.host.settings.mist h.solves.periodic.slots t
  change s.orbit.law.base.Damped s.orbit.g n (s.orbit.ray t)
  rw [Frozen.Damped, ← m.a s.orbit.g, ← m.C]
  exact hd _ (h.ray_tube t)

end OAI.MathematicalPhysics.VacuumCollapse.StableAttractors.Steer.Voice
