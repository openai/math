module

public import OAI.MathematicalPhysics.VacuumCollapse.LightFocusing.Beam.Reduction.ReductionTrail
public import OAI.MathematicalPhysics.VacuumCollapse.LightFocusing.Beam.Auxiliary.ReductionEval
public import OAI.MathematicalPhysics.VacuumCollapse.LightFocusing.Beam.Birth.API
public import OAI.MathematicalPhysics.VacuumCollapse.LightFocusing.Beam.RFBase

/-!
# From ADM seeds to exact solutions

Given:

* seed launch operators (lo and hi) with the indicated principal
  symbols for the state;
* evolution equation feedback operators X and A with the indicated
  principal symbols,

there is a Braid with prescribed polarization power. For every vacuum
sheet of initial data, we obtain smooth leg and spin seeds whose launch
agrees exactly with this Braid. Further, any sufficiently small smooth
solution trail starting at these seeds gives a coherent metric, solving
the vacuum equations on the slab with initial slice data matching the
background off the prescribed region.

All objects here are standard.
-/

namespace OAI.MathematicalPhysics.VacuumCollapse.LightFocusing.Beam.Reduction

set_option autoImplicit false

@[expose] public section

noncomputable section
open SmoothBranching
open scoped VacuumCollapse.Extensions.Matrix

open scoped Topology ContDiff Matrix Matrix.Norms.Elementwise
open scoped SmoothBranching.FastInstances SmoothBranching.FastInstances.Normed SmoothBranching.FastInstances.Elementwise

sb_fix_matrix

open SmoothBranching.CEFE

open SmoothBranching.Micro SmoothBranching.Stat.Rf Birth

abbrev Loom := Braid I (Idx LegSp) (Idx SpinSp)

variable {Y : Mfd 3} [Pack Y]

structure Grows (b : Auxiliary Y) (D : Set Y) (L : BudLo) (H : BudHi)
    (X : Vel) (A : Amp) (ε : ℝ) (s : Loom) : Prop where
  tame : s.Tame
  matches_front : s.Matches b D
  fits {d} : Sheet (b.folio D) d → ∃ seed : Bud,
    seed.Reg b ∧ s.launch (b.folio D) d = seed.launch Y L H ∧
    ∀ q : Trail, q.Good b X A ε → q.Start Y seed →
      LocalResult b D (q.metric b)

structure Starter (b : Auxiliary Y) (L : BudLo) (H : BudHi) : Prop where
  low : Sings 1 L (fun z => b.length z • inLeft LegSp SpinSp)
  high : Sings 0 H (fun _ => inRight LegSp SpinSp)

structure Feedback (b : Auxiliary Y) (X : Vel) (A : Amp) : Prop where
  vel : RF.Layer Y 0 X (b.eval twist)
  amp : RF.Layer Y 0 A (b.eval addition)

class GrowAPI : Prop where
  grow {Y : Mfd 3} [Pack Y] {b : Auxiliary Y} (D : Set Y)
    {L H X A} : Starter b L H → Feedback b X A →
      ∃ ε : ℝ, 0 < ε ∧ ∃ s, Grows b D L H X A ε s

end
end

end OAI.MathematicalPhysics.VacuumCollapse.LightFocusing.Beam.Reduction
