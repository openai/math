module

public import OAI.MathematicalPhysics.VacuumCollapse.StableAttractors.Wedge.Shell
public import OAI.MathematicalPhysics.VacuumCollapse.StableAttractors.Accelerate

import OAI.MathematicalPhysics.VacuumCollapse.StableAttractors.Wedge.Contact -- internal
import OAI.MathematicalPhysics.VacuumCollapse.StableAttractors.Source.Motion -- internal
import OAI.MathematicalPhysics.VacuumCollapse.StableAttractors.Source.PoseAPI -- internal
import OAI.MathematicalPhysics.VacuumCollapse.StableAttractors.Source.Read -- internal
import OAI.MathematicalPhysics.VacuumCollapse.StableAttractors.JEq

-- internal

/-!
# Transferring slice alignment

The frame equation establishes zero skew. This depends only on spatial
jets at the axis.
-/

namespace OAI.MathematicalPhysics.VacuumCollapse.StableAttractors.Wedge

set_option autoImplicit false
open scoped Accelerate

public section

noncomputable section

open Cyl Source

variable {c : Config} {b : Rates} {t : ℝ}

section Pose

variable {p : ℝ → Pose c} {g : GField}

theorem skew_of_pose (hp : CAt 1 p t) (hz : (p t).Valid)
    (hg : TemporalAt (c.N+1) g ((p t).event t))
    (hd : HasDerivAt p (poseVel (g ∘ X.cons t) b (p t)) t) :
    skew c b (pullMetric (chart p) g ∘ X.cons t) = 0 := /-impl-/ by
  refine (pose_skew hp hz hg b).trans ?_
  change (p t).action (poseVel (g ∘ X.cons t) b (p t) - deriv p t) = 0
  rw [hd.deriv, sub_self, ← hz.iso_apply, map_zero]

theorem skew_of_frame {z : ℝ → Frame c} (hp : CAt 1 z t) (hz : (z t).Valid)
    (hg : TemporalAt (c.N+1) g ((z t).1.event t))
    (hd : HasDerivAt z (frameVel g b t (z t)) t) :
    skew c b (pullMetric (chart (fun s => (z s).1)) g ∘ X.cons t) = 0 := /-impl-/
  skew_of_pose hp.fst hz hg hd.fst

end Pose

section Tape

variable {g h : X 3 → Mat 4}

/-- Equality depends only on the tape. Also usable for polynomial extensions,
so only require smoothness of contact at the common axis matrix. -/
theorem skew_eq_tape'
    (hg : CAt (c.N+1) g focus) (hh : CAt (c.N+1) h focus)
    (he : tape (c.N+1) g focus = tape (c.N+1) h focus)
    (hc : CAt (c.N+1) (Function.uncurry contact) (g focus, 0)) :
    skew c b g = skew c b h := /-impl-/ by
  have j : JEq focus (c.N+1) g h :=
    ⟨hg, hh, fun w hw => congrFun he ⟨w, by exact_mod_cast hw⟩⟩
  have fst := j.pre (p := Prod.fst) (y := pole) contDiffAt_fst
  have s := (fst.prodMk (.refl contDiffAt_snd)).post hc
  refine congrArg (· - (target c b).1) (funext fun i => ?_)
  refine (read_pds _ s.left i).trans ((s.jets i.word ?_).trans (read_pds _ s.right i).symm)
  exact_mod_cast i.word_len

theorem skew_eq_tape
    (hg : CAt (c.N+1) g focus) (hh : CAt (c.N+1) h focus)
    (he : tape (c.N+1) g focus = tape (c.N+1) h focus)
    (ht : Temporal (g focus)) :
    skew c b g = skew c b h := /-impl-/
  skew_eq_tape' hg hh he ((contact_reg ht 0).lower le_top)

end Tape

end
end

end OAI.MathematicalPhysics.VacuumCollapse.StableAttractors.Wedge
