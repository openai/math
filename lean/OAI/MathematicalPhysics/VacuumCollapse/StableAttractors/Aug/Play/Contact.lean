module

public import OAI.MathematicalPhysics.VacuumCollapse.StableAttractors.Aug.Host
public import OAI.MathematicalPhysics.VacuumCollapse.StableAttractors.Source.Config.SecondReady
public import OAI.MathematicalPhysics.VacuumCollapse.StableAttractors.Source.Velocity
import OAI.MathematicalPhysics.VacuumCollapse.StableAttractors.CalcPD -- internal
import OAI.MathematicalPhysics.VacuumCollapse.StableAttractors.Aug.Play.ChartAPI -- internal
import OAI.MathematicalPhysics.VacuumCollapse.StableAttractors.SecondAugMeasures -- internal
import OAI.MathematicalPhysics.VacuumCollapse.StableAttractors.ER.Ports

-- internal

/-!
# Using the source velocity API at the event of a background solution
-/

public section

namespace OAI.MathematicalPhysics.VacuumCollapse.StableAttractors.Aug.Play

set_option autoImplicit false

variable {c : Source.Config} {p : Play c}

theorem event_ray (p : Play c) (t : ℝ) : (p.slots t).pose.event t = p.ray t := rfl

variable [c.Ready]

theorem Solves.usable (hp : p.Solves) (hv : p.Valid)
    (hf : Source.Good c p.rates) (hs : p.Settings) (t : ℝ) :
    Source.Usable (c.arity+1) p.par.base p.g p.rates t (p.slots t) := /-impl-/ by
  have hy : p.ray t ∈ p.lab Set.univ := ⟨_, ⟨hv.ray t, trivial⟩, rfl⟩
  have ht := hp.charts.domain_subset hv ((Charts.lab _).mp hy).1
  refine ⟨hf, hp.charts.pose_valid t, ?_, ?_, ?_⟩ <;> rw [event_ray]
  · exact hp.sol.ok.temporal _ hy
  · exact (hp.sol.reg.g _ hy).lower c.arity_one_W
  · exact (ER.Ports.base_data (k := ⊤) hs.base ht).lower le_top

theorem Host.usable (h : p.Host) (t : ℝ) :
    Source.Usable (c.arity+1) p.par.base p.g p.rates t (p.slots t) :=
  h.solves.usable h.stage h.feed.rates h.settings t

end OAI.MathematicalPhysics.VacuumCollapse.StableAttractors.Aug.Play
