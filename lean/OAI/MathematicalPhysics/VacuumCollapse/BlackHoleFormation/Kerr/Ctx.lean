module

public import OAI.MathematicalPhysics.VacuumCollapse.BlackHoleFormation.Kerr.Hist.Hist
public import OAI.MathematicalPhysics.VacuumCollapse.BlackHoleFormation.Kerr.Err.Err
public import OAI.MathematicalPhysics.VacuumCollapse.BlackHoleFormation.Kerr.Rel

/-!
# Context of the stability estimates

A `Ctx` consists of a pair of (families of) solutions, a reference parameter,
comparison scale, etc. This is the common setup of the stability argument.
We work with genuine smooth solutions on the entire tube, not just on prefixes;
we work directly with differences, not variations, and the **same** estimates
do single-solution stability and Lipschitz stability. We will first apply the
main estimate with second solution the reference itself.
The parameter of each solution may vary (smoothly) with time.

At this level, no driver hypothesis (nor speed, small data, bootstrap bounds,
etc.) is imposed; nor do we assume duration is appreciable.
-/

namespace OAI.MathematicalPhysics.VacuumCollapse.BlackHoleFormation.Kerr

set_option autoImplicit false
@[expose] public section
noncomputable section

open SmoothBranching
open scoped Extensions.Matrix
open scoped SmoothBranching.FastInstances SmoothBranching.FastInstances.Normed SmoothBranching.FastInstances.Elementwise
open scoped Matrix Matrix.Norms.Elementwise ContDiff
sb_fix_matrix
open SmoothBranching.CEFE

open SmoothBranching.Ultra

lemma Tube.Good.band {u : Tube} {T : ℝ} (h : u.Good T)
    {z : V 4} (hz : z ∈ u.dom T) : x z ∈ Model.band :=
  ⟨lt_trans (by norm_num) (h.x_pos hz), (hz.2.2.trans h.inner.2).trans_lt (by norm_num)⟩

structure Sheet (d : Drum) where
  h : Hy Hist
  valid : ∀ [UIdx], h.Valid d.zone.set

namespace Sheet

variable {d : Drum} (s : Sheet d)

def ref : Hy (V 4) := s.h.ref

def p : Jet d.zone (V 4) :=
  Jet.of _ (fun z => s.h.p (z 0)) fun z => s.valid.cd_param z.property

def u : Jet d.zone Raw :=
  Jet.of _ s.h.u fun z => s.valid.cd z.property

def model : Jet d.zone Raw :=
  Jet.of _ s.h.model fun z => s.valid.cd_model z.property

/-- Deviations from instantaneous Kerr, and of parameter from reference. -/
def err : Err d where
  a := Jet.of _ s.h.errA fun z => s.valid.cd_errA z.property
  w := Jet.of _ s.h.errW fun z => s.valid.cd_errW z.property
  p := s.p - Jet.const _ s.ref

lemma err_p : s.err.p = s.p - Jet.const _ s.ref := rfl

variable [UIdx] (z : d.zone.Loc)

lemma represents_p : Zone.Represents s.p.run (fun z => s.h.p (z 0)) :=
  ⟨fun z => s.valid.cd_param z.property, fun _ => rfl⟩

lemma represents_u : Zone.Represents s.u.run s.h.u :=
  ⟨fun z => s.valid.cd z.property, fun _ => rfl⟩

lemma represents_model : Zone.Represents s.model.run s.h.model :=
  ⟨fun z => s.valid.cd_model z.property, fun _ => rfl⟩

lemma represents_errA : Zone.Represents s.err.a.run s.h.errA :=
  ⟨fun z => s.valid.cd_errA z.property, fun _ => rfl⟩

lemma represents_errW : Zone.Represents s.err.w.run s.h.errW :=
  ⟨fun z => s.valid.cd_errW z.property, fun _ => rfl⟩

lemma model_eq : s.model z = Model.raw (s.p z) z.val := rfl

lemma small : ‖s.p z‖ < 1/100 := s.valid.small z.property

lemma I : (s.u z).I = Model.I z.val := s.valid.I z.property

lemma det : (s.u z).cof.det ≠ 0 := (s.valid.vac z.property).det

lemma I_model : (s.model z).I = Model.I z.val := rfl

lemma det_model : (s.model z).cof.det ≠ 0 := s.valid.det_model z.property

lemma err_a : s.err.a z = (s.u z).A - (s.model z).A := rfl

lemma err_w : s.err.w z = weyl (s.u z) - weyl (s.model z) := rfl

lemma ref_small : ‖s.ref‖ < 1/100 := by
  obtain ⟨z, hz⟩ := (d.good.mono d.good.zero_mem).face_nonempty
  simpa only [ref, Hist.ref, hz.1] using s.valid.small (d.tube.face_subset d.good.zero_mem hz)

end Sheet

/-- Context of the stability estimates. -/
structure Ctx where
  d : Drum
  s : Sheet d
  s' : Sheet d
  ε : Hy ℝ
  N : ℕ
  inner : ∀ [UIdx], d.tube.a = 0.50001
  wall : d.tube.b d.top ≺₀ 1
  same : ∀ [UIdx], (s.ref : V 4) = s'.ref
  refTiny : ‖s.ref‖ ≺₀ 1
  pos : ∀ [UIdx], 0 < ε
  tiny : ε ≺₀ 1
  large : 1200 ≤ N

namespace Ctx

variable (c : Ctx)

/-- Differences of errors. -/
def err : Err c.d := c.s.err - c.s'.err

lemma same' : @Sheet.ref _ c.s = @Sheet.ref _ c.s' := funext fun _ => c.same

lemma refTiny' : ‖c.s'.ref‖ ≺₀ 1 := by rw [← c.same']; exact c.refTiny

lemma ne : Ev (c.ε ≠ 0) := Ev.of_forall c.pos.ne'

lemma err_p : c.err.p = c.s.p - c.s'.p := by
  change (c.s.p - Jet.const _ c.s.ref) - (c.s'.p - Jet.const _ c.s'.ref) = _
  rw [c.same', sub_sub_sub_cancel_right]

end Ctx

end
end

end OAI.MathematicalPhysics.VacuumCollapse.BlackHoleFormation.Kerr
