module

public import OAI.MathematicalPhysics.VacuumCollapse.BlackHoleFormation.Kerr.Ctx
public import OAI.MathematicalPhysics.VacuumCollapse.BlackHoleFormation.Kerr.Hist.GaugeMoreValid

/-!
# Driver hypothesis for the estimates

Required on both sheets being compared, hence by linearity we have
a feedback law for the difference.
-/

public section

namespace OAI.MathematicalPhysics.VacuumCollapse.BlackHoleFormation.Kerr

set_option autoImplicit false
noncomputable section

open SmoothBranching.CEFE Kerr.Thread SmoothBranching.CEFE.Thread Kerr.Gauge SmoothBranching.CEFE.Gauge
open Filter Set
open scoped SmoothBranching.FastInstances SmoothBranching.FastInstances.Normed Topology ContDiff

open SmoothBranching.Ultra

variable [Ctrl]

@[expose] def Sheet.MoreValid {d : Drum} (s : Sheet d) : Prop :=
  ∀ [UIdx], s.h.MoreValid d.zone.set

lemma Sheet.MoreValid.far {d : Drum} {s : Sheet d} (v : s.MoreValid)
    [UIdx] (z : d.zone.Loc) (hx : x z.val ≤ 0.2) :
    ∑ i, X z.val i • s.err.a z i = 0 :=
  (Hist.MoreValid.far v z.property z.property.1.1 hx).self_of_nhds

structure Ctx.Feedback (c : Ctx) : Prop where
  left : c.s.MoreValid
  right : c.s'.MoreValid

lemma Ctx.Feedback.play {c : Ctx} (v : c.Feedback)
    [UIdx] (k : ℕ) (z : c.d.zone.Loc) (ht : z.val 0 ∈ Icc (tick k) (tick k + 32)) :
    ∀ᶠ y in 𝓝 z.val,
      Play (c.s.h.errA - c.s'.h.errA) (deriv c.s.h.p - deriv c.s'.h.p) (tick k) y :=
  ((v.left k _ z.property ht).and (v.right k _ z.property ht)).mono
    fun _ h => h.1.sub h.2

end

end OAI.MathematicalPhysics.VacuumCollapse.BlackHoleFormation.Kerr
