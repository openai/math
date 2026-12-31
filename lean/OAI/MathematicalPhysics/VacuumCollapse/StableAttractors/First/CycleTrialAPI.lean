module

public import OAI.MathematicalPhysics.VacuumCollapse.StableAttractors.First.CycleAPI
public import OAI.MathematicalPhysics.VacuumCollapse.StableAttractors.First.Run
import OAI.MathematicalPhysics.VacuumCollapse.StableAttractors.First.CycleFrameFreeze -- internal
import OAI.MathematicalPhysics.VacuumCollapse.StableAttractors.First.CycleCanvas -- internal
import OAI.MathematicalPhysics.VacuumCollapse.StableAttractors.CalcCv

-- internal

/-!
# Some immediate corollaries of the macro cycle bundle

We also spell out the pointwise-topology continuity of the frame.
-/

namespace OAI.MathematicalPhysics.VacuumCollapse.StableAttractors.First

set_option autoImplicit false

open Filter Solve

private theorem closed [Cut] :
    UsuallyT (Closed (depth^4) per cube (fun u => (wheel u).frame)) := by
  apply lastly
  exact Eventually.mono wheel_bundle fun _ h b p hb hp => (h b p hb hp).closed

public theorem Solve.Closed.continuousOn {n k : ℕ} {D : Set (X 4)} {u : X 4 → Frame}
    (h : Closed n k D u) (hk : 0 < k) : ContinuousOn u D := /-impl-/ by
  intro x hx
  refine tendsto_of_follows fun y c => ?_
  have hy := c.eventually self_mem_nhdsWithin
  exact (Gear.Freeze.of_norm_cv (n := 0) hk
    (hy.mono fun _ z => (h.1 _ z).1) (h.1 _ hx).1 ((h.2 x hx).comp c)
    (by push_cast; linarith)).cv_frame

attribute [local instance] Run.curr

public section

variable [Cut] [Run]

theorem wheel_closed : Ev (Closed (depth^4) per cube (fun u => (wheel u).frame)) :=
  Run.ap closed

theorem wheel_allowed {u : ℋ (X 4)} (hu : Ev (u ∈ cube)) :
    Ev ((wheel u).Allowed false Red.lip) := by
  evt [hu, wheel_closed] with hu h
  exact (h.1 u hu).2.1.1

theorem wheel_frame_cont : Ev (ContinuousOn (fun u => (wheel u).frame) cube) :=
  wheel_closed.mono fun h => h.continuousOn (Nat.pos_of_ne_zero (NeZero.ne per))

theorem wheel_cont : Ev (ContinuousOn wheel cube) :=
  wheel_frame_cont.mono fun h => h.fst

end

end OAI.MathematicalPhysics.VacuumCollapse.StableAttractors.First
