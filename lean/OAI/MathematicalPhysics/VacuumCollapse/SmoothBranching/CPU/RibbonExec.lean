module

public import OAI.MathematicalPhysics.VacuumCollapse.SmoothBranching.CPU.RibbonColors
public import OAI.MathematicalPhysics.VacuumCollapse.SmoothBranching.Stab.Req.Feasible
import OAI.MathematicalPhysics.VacuumCollapse.SmoothBranching.ManCoordsTX

/-!
# Reading marks in execution

Vm, Vn; CPU ticket readout. Use `ColorsExec` given `Req.Feasible` (e.g. by
`Trial.Feasible.req`). Centered fields: evaluate at a mark or nearby by
giving displacement, even when absolute time is not moderate. Compare
`ReadComp` in `CPU.Reader.Exec`. Centers are available after subtracting
cycle time. Socket/gate labels fixed (`Hy`), cycle index free (`Var`).
Use the higher precision for coherence.

This is on clean ribbons; actual smoothed ribbons needn't be accessed
in execution.
-/

namespace OAI.MathematicalPhysics.VacuumCollapse.SmoothBranching.CPU

set_option autoImplicit false
@[expose] public section

open Param Ultra Stab Code Feas
open Ultra.Budget (level)
open scoped Matrix.Norms.Elementwise FastInstances FastInstances.Normed

section
variable [Session]

/-- Evaluation on the halo (infinitesimal neighborhood of 0 at
level `YY`), also under workload refinement. -/
def HaloExec (p : Precision) (W : Work) {n : ℕ} {E : Type} [Coords E]
    (f : Var (V n → E)) : Prop :=
  ∀ ⦃w : Work⦄, w ⊒[model] W →
    ∀ {x : Var (V n)}, Comp (plan p) w x →
      (∀ [Point], Active w → ‖x‖ ≺[level YY] 1) →
      Comp (plan p) w (f x)

variable {p : Precision} {W W' : Work}

namespace HaloExec
open scoped Ultra.Grow
variable {n : ℕ} {E : Type} [Coords E] {f : Var (V n → E)}

lemma mono (h : HaloExec p W f) (e : W' ⊒[model] W) : HaloExec p W' f :=
  fun _ i => h (i.trans e)

lemma app (h : HaloExec p W f) {x : Var (V n)} (cx : Comp (plan p) W x)
    (hx : ∀ [Point], Active W → ‖x‖ ≺[level YY] 1) : Comp (plan p) W (f x) :=
  h .rfl cx hx

lemma at_zero (h : HaloExec p W f) : Comp (plan p) W (f 0) :=
  h.app Comp.zero (fun _ => by simp only [norm_zero]; ugrow [])

end HaloExec

structure Face.Exec (p : Precision) (W : Work) (o : Var ℝ) (f : Var Face) : Prop where
  center : Comp (plan p) W (f.center - tx o 0)
  normal : Comp (plan p) W f.normal
  phase : HaloExec p W (fun x => f.phase (f.center + x))
  side : HaloExec p W (fun x => f.side (sp f.center + x))
  chart : HaloExec p W (fun x => f.chart (f.center + x))
  shift : HaloExec p W f.shift

structure Hinge.LogicExec (p : Precision) (W : Work) (h : Var Hinge) : Prop where
  offset : HaloExec p W h.offset
  patch : HaloExec p W h.patch
  jac : HaloExec p W h.jac

structure RedFuse.Exec (p : Precision) (W : Work) (c : Var (SmoothBranching.V 4)) (r : Var RedFuse) :
    Prop where
  a : Comp (plan p) W r.a
  V : HaloExec p W (fun x => r.V (c + x))
  T : HaloExec p W (fun x => r.T (c + x))
  B : HaloExec p W (fun x => r.B (c + x))
  Y : HaloExec p W (fun x => r.Y (c + x))

lemma Face.Exec.mono {o : Var ℝ} {f : Var Face} (h : Exec p W o f)
    (e : W' ⊒[model] W) : Exec p W' o f :=
  ⟨h.center.mono e, h.normal.mono e, h.phase.mono e, h.side.mono e, h.chart.mono e, h.shift.mono e⟩

lemma Hinge.LogicExec.mono {l : Var Hinge} (h : LogicExec p W l)
    (e : W' ⊒[model] W) : LogicExec p W' l :=
  ⟨h.offset.mono e, h.patch.mono e, h.jac.mono e⟩

lemma RedFuse.Exec.mono {c : Var (SmoothBranching.V 4)} {r : Var RedFuse} (h : Exec p W c r)
    (e : W' ⊒[model] W) : Exec p W' c r :=
  ⟨h.a.mono e, h.V.mono e, h.T.mono e, h.B.mono e, h.Y.mono e⟩

lemma Face.Exec.center_zero {f : Var Face} (h : Exec p W 0 f) : Comp (plan p) W f.center := by
  simpa only [tx_zero_zero, sub_zero] using h.center

end

variable [Cal.Device] [Cal.Program] [Built] [Bench] [Stock] [Colors]
open Hb (Socket)

class ColorsExec : Prop where
  socket [Session] {p} {W : Work} {q : Var Req} (h : Req.Feasible p W q) {x : Hy Socket}
      (hx : Ev (x ∈ circuit.sockets)) (i : Var ℤ) :
    Face.Exec p W (cal.time i) (Colors.face (factory q) x i)
  mark [Session] {p} {W : Work} {q : Var Req} (h : Req.Feasible p W q) {g : Hy Gate}
      (hg : Ev (g ∈ circuit.gates)) (i : Var ℤ) :
    Comp (plan p) W (Colors.mark (factory q) g i - tx (cal.time i) 0)
  frame [Session] {p} {W : Work} {q : Var Req} (h : Req.Feasible p W q) {g : Hy Gate}
      (hg : Ev (g ∈ circuit.gates)) :
    Comp (plan p) W (Colors.frame (factory q) g)
  scale [Session] {p} {W : Work} {q : Var Req} (h : Req.Feasible p W q) {g : Hy Gate}
      (hg : Ev (g ∈ circuit.gates)) :
    Comp (plan p) W (Colors.scale (factory q) g)
  logic [Session] {p} {W : Work} {q : Var Req} (h : Req.Feasible p W q) {g : Hy Gate}
      (hg : Ev (g ∈ circuit.emitters)) (i : Var ℤ) :
    Hinge.LogicExec p W (Colors.hinge (factory q) g i)
  red [Session] {p} {W : Work} {q : Var Req} (h : Req.Feasible p W q) {g : Hy Gate}
      (hg : Ev (g ∈ circuit.writes)) (i : Var ℤ) :
    RedFuse.Exec p W (Colors.mark (factory q) g i) (Colors.red (factory q) g i)

namespace ColorsExec
variable [ColorsExec] [Session] {p : Precision} {W : Work} {q : Var Req}

lemma socket_zero (h : Req.Feasible p W q) {x : Hy Socket} (hx : Ev (x ∈ circuit.sockets)) :
    Face.Exec p W 0 (Colors.face (factory q) x 0) := by
  simpa only [Calendar.time_zero] using socket h hx 0

lemma mark_zero (h : Req.Feasible p W q) {g : Hy Gate} (hg : Ev (g ∈ circuit.gates)) :
    Comp (plan p) W (Colors.mark (factory q) g 0) := by
  simpa only [Calendar.time_zero, tx_zero_zero, sub_zero] using mark h hg 0

end ColorsExec

end

end OAI.MathematicalPhysics.VacuumCollapse.SmoothBranching.CPU
