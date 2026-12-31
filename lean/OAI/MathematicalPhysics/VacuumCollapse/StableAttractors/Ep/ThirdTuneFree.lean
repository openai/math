module
public import OAI.MathematicalPhysics.VacuumCollapse.StableAttractors.ThirdKitCast
public import OAI.MathematicalPhysics.VacuumCollapse.StableAttractors.Ep.ThirdTuneGatePatch
public import OAI.MathematicalPhysics.VacuumCollapse.StableAttractors.Lens.ThirdLensShot

import OAI.MathematicalPhysics.VacuumCollapse.StableAttractors.Ep.Clearance.ThirdTuneSideBySide -- internal
import OAI.MathematicalPhysics.VacuumCollapse.StableAttractors.Tactic.Generic -- internal
import OAI.MathematicalPhysics.VacuumCollapse.StableAttractors.CalcEvRW -- internal
import OAI.MathematicalPhysics.VacuumCollapse.StableAttractors.VDom

-- internal

/-!
# The free flights

Clear estimates for outbound rays (including final continuations
from receiving ports) and near the gates. Applies to arbitrary phase
inputs in the right neighborhood; includes non-caustic estimate for
the front. See Kit.4, EFill.3; print aim yields actual contact after
duct assembly.
-/

namespace OAI.MathematicalPhysics.VacuumCollapse.StableAttractors.Ep

set_option autoImplicit false

@[expose] public section
noncomputable section

open scoped EvRW Tactic.Generic VDom
open Kit Tune StableAttractors.Lens Kit.Lens

section
variable [Epoch]

/-- End ray behavior on a free stem, for one launch pose.
Time range ≤ stop, with power-small overshoot. -/
structure FreeEnd (p : ℋ Port) (i : ℋ ℤ) (t : ℋ ℝ) (w : ℋ Pose) : Prop where
  /-- Includes frequency, flows, transport, sharp symbol bounds. -/
  clear :
    ClearFlight (ER.tensor g0) (sillAt p.gate i).time t w (K.val ^ z)
  regular :
    (Ev (board.Regular p) ∨ ¬ K.Lo 0 (t - (sillAt p.gate i).time)) →
    ClearFlight (ER.tensor g0) (sillAt p.gate i).time t w (H.val ^ (0.01 : ℝ))
  /-- Low derivatives bounded even for printing. -/
  low :
    K.g.Drift 3 (Shot.pose (ER.tensor g0) (sillAt p.gate i).time) (t, w) 1 1
  det :
    K.Lo 0
      (frontD (ER.tensor g0) (sillAt p.gate i).time w t
        (frontSeed (ER.tensor g0) (sillAt p.gate i).time
          ((sillAt p.gate i).center (optic.label p)))).det
  track :
    ¬ K.Lo 0 (Ray.dir (Shot.pose (ER.tensor g0) (sillAt p.gate i).time (t, w))
      - Ray.dir ((Cast.stem p i).pose t))

structure FreeStem (p : ℋ Port) (i : ℋ ℤ) : Prop where
  time : Ev ((sillAt p.gate i).time = (Cast.stem p i).u ∧
    (sillAt p.gate i).time = gateTime + mark i)
  near {t : ℋ ℝ} {w : ℋ Pose} :
    (¬ K.Lo 0 (t - (sillAt p.gate i).time)) →
    (¬ K.Lo 0 (w - (sillAt p.gate i).center (optic.label p))) →
    FreeEnd p i t w
  exit {t : ℋ ℝ} {w : ℋ Pose} :
    Ev (¬ board.IsWire p) →
    Ev ((sillAt p.gate i).time ≤ t) →
    (¬ K.Lo 0 (max 0 (t - (Cast.stem p i).stop 50))) →
    (¬ K.Lo 0 (w - (sillAt p.gate i).center (optic.label p))) →
    (Ev (board.Printing p) → H.Bd (-0.4) (w - (sillAt p.gate i).center (optic.label p))) →
    FreeEnd p i t w

class FreeStems : Prop where
  good {p : ℋ Port} (i : ℋ ℤ) : Ev (board.HasPort p) → FreeStem p i

end

theorem freeStems : Usually FreeStems := /-impl-/
  open Clearance in by
    generic[4] e =>
      have : Ladder := demand% ladder
      have c := demand% captain
      constructor
      intro p i hp
      have time := c.time (i := i) hp
      have go {t : ℋ ℝ} {w : ℋ Pose} (h : Last p i t) (near : ¬ K.Lo 0 (w - sent p i))
          (extra : ¬ Dry p i t → H.Bd (-0.4) (w - sent p i)) : FreeEnd p i t w := by
        obtain ⟨b, h', hw⟩ := c.allowance h near extra
        constructor
        · evrw [time]
          exact c.clear h' hw
        · evrw [time]
          rintro (reg|short)
          · exact c.macro_clear h' hw (Or.inr (reg.mono fun r => r.2))
          · exact c.macro_clear h' hw (Or.inl (by vdom! [short]))
        · evrw [time]; exact c.low_pose h' hw
        · evrw [time]; exact c.det h' hw
        · evrw [time]; exact c.track h' hw
      refine ⟨time.mono (fun h => ⟨h, h.trans (start_time ..)⟩), ?_, ?_⟩
      · intro t w short near
        evrw [time] at short
        have short : Close t (Cast.stem p i).u := by vdom! [short]
        exact go ⟨hp, Or.inl short⟩ near (fun nd => (nd (Or.inl short)).elim)
      · intro t w final after before near extra
        evrw [time] at after
        refine go ⟨hp, Or.inr ⟨final, after, before⟩⟩ near fun nd => extra ?_
        by_contra n
        exact nd (Or.inr (Ev.not_iff.mpr n))

end
end

end OAI.MathematicalPhysics.VacuumCollapse.StableAttractors.Ep
