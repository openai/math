module

public import OAI.MathematicalPhysics.VacuumCollapse.SmoothBranching.Hb.FramesAPI
public import OAI.MathematicalPhysics.VacuumCollapse.SmoothBranching.ExecRay

/-!
# Computability of marks in the ticket construction

Vq, Vm–s. `MarkExecAPI` closes execution under reading marks,
including the exact phases near the events. This works in the high
precision (as needed for verification tests on trials, or for
coherence checks) and also in the low precision (e.g., actually
computing the data of the programs). The reference setup is fixed at
level `YY`, and need not itself have computable metric or knobs.
Execution is on nearby data and with *positive* reciprocal slips,
not on the reference (parabolic) station. We assume a lower bound to
control the length of computations involving the slots.

-/

@[expose] public section

namespace OAI.MathematicalPhysics.VacuumCollapse.SmoothBranching.Hb

set_option autoImplicit false

noncomputable section
open scoped VacuumCollapse.Extensions.Matrix

open Filter Set Matrix Code
open scoped Topology
open scoped ContDiff Matrix.Norms.Elementwise
open Bichar hiding Phase

set_option genSizeOf false
set_option genInjectivity false
open scoped FastInstances FastInstances.Elementwise
open scoped FastInstances.Normed
sb_fix_matrix

open Ultra Feas CPU
open Param (YY ReaderLvl)
open Ultra.Budget (level)

section
variable [Session]

/-- Computability of design data needed for the rows.
Only jets of link targets, not germs, are required. -/
structure Design.Request (p : Precision) (W : Work) (c : Hy Circuit) (d : Hy Design) :
    Prop where
  rate {n : Hy Node} (hn : Ev (n ∈ c.nodes)) : Comp (plan p) W (d.rate n)
  normal {a : Hy Arm} (ha : Ev (a ∈ c.arms)) : Comp (plan p) W (d.normal a)
  target {e : Hy Link} {m : Hy (DKey 3)} (he : Ev (e ∈ c.links))
      (hm : Ev (m.card ≤ d.J)) :
    Comp (plan p) W (Taylor.coeff (d.target e) m)

lemma Design.Request.mono {p : Precision} {W W' : Work} {c : Hy Circuit} {d : Hy Design}
    (h : Design.Request p W c d) (r : W' ⊒[model] W) :
    Design.Request p W' c d :=
  ⟨fun hn => (h.rate hn).mono r, fun ha => (h.normal ha).mono r,
    fun he hm => (h.target he hm).mono r⟩

namespace MarkKit

/-- Kit works at the reference setup with sufficient regularity
allowance, and has the extra `Ready` property needed for computational
use. The working region can be e.g. a cylinder. -/
structure Reference [Skill] (j : Hy Job) (k : Hy MarkKit) (U : Hy (Set (V 4)))
    (g₀ : Hy Met) (z₀ : Hy (Knob → ℝ)) : Prop where
  job : Std YY j
  kit : Std YY k
  region : Std YY U
  metric : Std YY g₀
  knobs : Std YY z₀
  a : Std ReaderLvl j.a
  top : Ev (j.tier = .top)
  echoes : Ev (Function.Periodic (fun x => x ∈ interior U) (tx j.P 0))
  works : Ev (k.Works j j.loss)
  ready : Ev (k.Ready j)
  accepts : Ev (k.Accepts j U g₀ z₀ 0)

/-- Nearby input. For row computation we will also require tilt input.

The lower bound on reciprocal slip has some slack since the actual
opening `D` is eventually at least twice the reciprocal slip. -/
structure Close [Point] (j : Hy Job) (U : Hy (Set (V 4)))
    (g₀ : Hy Met) (z₀ : Hy (Knob → ℝ))
    (g : Hy Met) (z : Hy (Knob → ℝ)) (u : Hy (Node → ℝ)) : Prop where
  scenery : Scenery (3 * j.loss) g₀ (interior U) g
  periodic : Ev (Function.Periodic g (tx j.P 0))
  knobs {w : Hy Knob} (hw : Ev (w ∈ j.keys)) : NearStd YY (z₀ w) (z w)
  slip {n : Hy Node} (hn : Ev (n ∈ j.c.nodes)) : u n ≺[level YY] 1
  width {n : Hy Node} (hn : Ev (n ∈ j.c.nodes)) : Ev (1 ≤ 10^6 * (model.index : ℝ) * u n)

/-- Data to compute marks in a nearby geometry (enough to read exact
phases as well). To compute evaluation of rows, require also the
`Extras`. -/
structure Request [Skill] (p : Precision) (W : Work) (j : Hy Job) (k : Hy MarkKit)
    (U : Hy (Set (V 4))) (g₀ : Hy Met) (z₀ : Hy (Knob → ℝ))
    (g : Var Met) (z : Var (Knob → ℝ)) (u : Var (Node → ℝ)) : Prop where
  ref : Reference j k U g₀ z₀
  close : ∀ [Point], Feas.Active W → Close j U g₀ z₀ g z u
  period : Comp (plan p) W j.P
  metric : MetricOracle p W g (interior U)
  knobs {w : Hy Knob} (hw : Ev (w ∈ j.keys)) : Comp (plan p) W (z w)
  slip {n : Hy Node} (hn : Ev (n ∈ j.c.nodes)) : Comp (plan p) W (u n)

structure Extras (p : Precision) (W : Work) (j : Hy Job)
    (tilt : Var (TiltKey → ℝ)) : Prop where
  design : Design.Request p W j.c j.d
  close {w : Hy TiltKey} (hw : Ev (w ∈ j.tilts)) :
    ∀ [Point], Feas.Active W → tilt w ≺[level YY] 1
  tilts {w : Hy TiltKey} (hw : Ev (w ∈ j.tilts)) : Comp (plan p) W (tilt w)

section
variable {p : Precision} {W : Work} {j : Hy Job} {k : Hy MarkKit}
  {U : Hy (Set (V 4))} {g₀ : Hy Met} {z₀ : Hy (Knob → ℝ)}
  {g : Var Met} {z : Var (Knob → ℝ)} {u : Var (Node → ℝ)}
  {W' : Work} {tilt : Var (TiltKey → ℝ)}

lemma Request.mono [Skill] (h : Request p W j k U g₀ z₀ g z u) (r : W' ⊒[model] W) :
    Request p W' j k U g₀ z₀ g z u :=
  ⟨h.ref, fun a => h.close (a.up r), h.period.mono r, h.metric.mono r,
    fun hw => (h.knobs hw).mono r, fun hn => (h.slip hn).mono r⟩

lemma Extras.mono (h : Extras p W j tilt) (r : W' ⊒[model] W) : Extras p W' j tilt :=
  ⟨h.design.mono r, fun hw => fun a => h.close hw (a.up r), fun hw => (h.tilts hw).mono r⟩

end
end MarkKit

/-- Access near a point (use `Request.mono` for refinements). -/
def AccessNear (p : Precision) (W : Work) {n : ℕ} {E : Type} [Coords E]
    (f : Var (V n → E)) (y : Var (V n)) : Prop :=
  ∀ {x : Var (V n)}, Comp (plan p) W x →
    (∀ [Point], Active W → dist x y ≺[level YY] 1) →
    Comp (plan p) W (f x)

structure Sample.Access (p : Precision) (W : Work) (j : Hy Job) (s : Var Sample) : Prop where
  rate {n : Hy Node} (hn : Ev (n ∈ j.c.nodes)) : Comp (plan p) W (s.rate n)
  event {w : Hy Cord} (hw : Ev (w ∈ j.c.cords)) : Comp (plan p) W (s.event w)
  gate {a : Hy Gate} (ha : Ev (a ∈ j.c.gates)) : Comp (plan p) W (s.gate a)
  scale {a : Hy Gate} (ha : Ev (a ∈ j.c.gates)) : Comp (plan p) W (s.scale a)
  frame {a : Hy Gate} (ha : Ev (a ∈ j.c.gates)) : Comp (plan p) W (s.frame a)
  U {x : Hy Socket} (hx : Ev (x ∈ j.c.sockets)) : AccessNear p W (s.U x) (s.event x.cord)
  v {a : Hy Gate} (ha : Ev (a ∈ j.c.writes)) : AccessNear p W (s.v a) (s.gate a)
  linkLat {e : Hy Link} (he : Ev (e ∈ j.c.links)) : AccessNear p W (Hb.linkLat j.d s.z e) 0
  quotient {a : Hy Gate} (ha : Ev (a ∈ j.c.writes)) :
    AccessNear p W (Hb.quotient j.d s.z a) 0
  chart {a : Hy Gate} (ha : Ev (a ∈ j.c.gates)) : AccessNear p W (s.chart j.d a) 0
  jac {a : Hy Gate} (ha : Ev (a ∈ j.c.gates)) : AccessNear p W (jacmat (s.chart j.d a)) 0

namespace MarkKit

structure Access (p : Precision) (W : Work) (j : Hy Job) (k : Hy MarkKit)
    (g : Var Met) (z : Var (Knob → ℝ)) (u : Var (Node → ℝ)) : Prop where
  detune {n : Hy Node} (hn : Ev (n ∈ j.c.nodes)) : Comp (plan p) W (k.detune j g n)
  opening {n : Hy Node} (hn : Ev (n ∈ j.c.nodes)) : Comp (plan p) W (Hb.opening z u n)
  source : Comp (plan p) W (k.source j g)
  red : Comp (plan p) W (k.red j g)
  sample : Sample.Access p W j (k.sample j g z u)
  writeDen {a : Hy Gate} (ha : Ev (a ∈ j.c.writes)) :
    Comp (plan p) W (Hb.writeDen j g z (k.source j g) a)
  seedScreen : Comp (plan p) W (Hb.seedScreen g z (k.source j g))
  redScreen {t : Var ℝ} (ht : Comp (plan p) W t)
      (hb : ∀ [Point], Feas.Active W → t ≲[level YY] 1) :
    Comp (plan p) W (Hb.redScreen g z (k.source j g) t)

end MarkKit
end

open MarkKit (Request Extras Access)

/-- Computability of the mark readings. -/
class MarkExecAPI [Skill] : Prop where
  compute [Session] {p : Precision} {W : Work} {j : Hy Job} {k : Hy MarkKit}
      {U : Hy (Set (V 4))} {g₀ : Hy Met} {z₀ : Hy (Knob → ℝ)}
      {g : Var Met} {z : Var (Knob → ℝ)} {u : Var (Node → ℝ)}
      (h : Request p W j k U g₀ z₀ g z u) :
    Access p W j k g z u

  eval [Session] {p : Precision} {W : Work} {j : Hy Job} {k : Hy MarkKit}
      {U : Hy (Set (V 4))} {g₀ : Hy Met} {z₀ : Hy (Knob → ℝ)}
      {g : Var Met} {z : Var (Knob → ℝ)} {u : Var (Node → ℝ)}
      {tilt : Var (TiltKey → ℝ)} {r : Hy Row}
      (h : Request p W j k U g₀ z₀ g z u) (ht : Extras p W j tilt) (hr : Ev (r ∈ j.rows)) :
    Comp (plan p) W (k.eval j g z u tilt r)

namespace MarkKit.Request
export MarkExecAPI (compute eval)
end MarkKit.Request

end

end OAI.MathematicalPhysics.VacuumCollapse.SmoothBranching.Hb
