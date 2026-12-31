module

public import OAI.MathematicalPhysics.VacuumCollapse.StableAttractors.SecondTailHistory
public import OAI.MathematicalPhysics.VacuumCollapse.StableAttractors.SecondTailDeck
public import OAI.MathematicalPhysics.VacuumCollapse.StableAttractors.Aug.Play.SecondKernelUnstable
public import OAI.MathematicalPhysics.VacuumCollapse.StableAttractors.Source.Config.SecondReady
import OAI.MathematicalPhysics.VacuumCollapse.StableAttractors.Station.SecondKernelMemory -- internal
import OAI.MathematicalPhysics.VacuumCollapse.StableAttractors.Station.Good.SecondStationAPI -- internal
import OAI.MathematicalPhysics.VacuumCollapse.StableAttractors.SecondTailSmoothAPI -- internal
import OAI.MathematicalPhysics.VacuumCollapse.StableAttractors.CalcDom -- internal
import OAI.MathematicalPhysics.VacuumCollapse.StableAttractors.SecondTailRuns

-- internal

/-!
# Continued modes as full histories

We specialize `Memory` to homogeneous whole-line continuations of
unstable data, with the tail regularity upgrade. The extended field
chosen by the run itself (on the full play) passes the estimates on
any deck.
-/

namespace OAI.MathematicalPhysics.VacuumCollapse.StableAttractors.Station.Deck

set_option autoImplicit false

public section
noncomputable section

open Tail Aug Wedge Set

variable {c : Source.Config} [c.Ready] {s : Station c} {D : Drum}

theorem continued_clear (h : s.Deck D) (b : s.orbit.Unstable) (T : ℝ) :
    LinClear .ordinary s.v D s.orbit (Iio T) (fun t => Real.exp (-s.v.κ*t))
      0 (s.orbit.continued b) := /-impl-/ by
  have hr := h.good.memory.continued (G := .ordinary) (.const b) T h.good.source.pos
  have hc := h.upgrade_full (frostWeight.envelope le_rfl 0) (hr.history h.good D)
    (fun _ _ _ => WSmooth.zero)
  unfold frostWeight at hc
  simp only [sub_zero] at hc
  exact hc

end
end

end OAI.MathematicalPhysics.VacuumCollapse.StableAttractors.Station.Deck
