module

public import OAI.MathematicalPhysics.VacuumCollapse.SmoothBranching.CPU.RibbonTicket
public import OAI.MathematicalPhysics.VacuumCollapse.SmoothBranching.Ultra.Patch
import OAI.MathematicalPhysics.VacuumCollapse.SmoothBranching.ManCoordsTX

/-!
# Gate charts

Vocabulary for binding the sockets into four-way gates, and kinematic
properties used in annual work (clean and actual). See Hb6 (optical
requests and gauge conversion), Ci (wire propagation), Ck–Cn
(chamber computation).
* `Face.complete` canonical spatial inverse.
* `Face.diff` mismatch in coordinates of the stable face.
* `Hinge` gate sockets around one mark. `U` vector of input phases.
* `Hinge.Logic` chart properties (U invertible). `point` is the local
  inverse and `patch` this inverse read in output socket coordinates.
* `Hinge.Writes` fold relations and charts against a red reference.
* `Face.echo`, `Hinge.echo`, `RedFuse.echo` literal translation.

Patches `OnPatch YY`; use `.halo` to specialize within infinitesimal
distance (in budget `level YY`) and `.radius` to extract one radius for
several patches.
-/

namespace OAI.MathematicalPhysics.VacuumCollapse.SmoothBranching.CPU

set_option autoImplicit false
@[expose] public section
noncomputable section

open Code Stab Ultra Param
open Ultra.Budget (level)
open scoped FastInstances FastInstances.Normed

set_option genSizeOf false
set_option genInjectivity false

/-- Canonical closest-to-origin criterion for a local inverse. -/
def nearRoot (f : V 4 → V 4) (y : V 4) :=
  Classical.epsilon fun x => f x = y ∧ ∀ z, f z = y → ‖x‖ ≤ ‖z‖

def Face.complete (f : Face) : Face :=
  { f with
    pos := fun t z =>
      sp f.center + sp (nearRoot (fun v => f.chart (f.center + v)) (tx t z)) }

def Face.diff (a b : Face) (z : V 3) := b.phase (a.loc (tx 0 z)) - z 0

/-- A gate event and its sockets: `some` = input, `none` = output (unused
at write gates). -/
structure Hinge where
  mark : V 4
  arm : Option (Fin 4) → Face
  deriving Inhabited

namespace Hinge

variable (h : Hinge)

def U (x : V 4) (i : Fin 4) := (h.arm (some i)).phase x

def signed (x : V 4) := ∑ i, Hb.sign i * h.U x i

def offset := nearRoot (fun x => h.U (h.mark + x))

def point (u : V 4) := h.mark + h.offset u

def patch (u : V 4) := (h.arm none).chart (h.point u)

def jac (u : V 4) := |(fderiv ℝ h.patch u).det|

end Hinge

def RedFuse.chart (r : RedFuse) (x : SmoothBranching.V 4) :=
  tx (r.T x) (tx (r.V x) (r.Y x))

def Colors.hinge [Bench] [Colors] : Hy (Station → Gate → ℤ → Hinge) :=
  fun s g i => ⟨Colors.mark s g i, fun a => Colors.face s (.arm (.mk g a)) i⟩

def Ribbons.hinge [Ribbons] : Hy (Gate → ℤ → Hinge) :=
  fun g i => ⟨Ribbons.mark g i, fun a => Ribbons.cut (.arm (.mk g a)) i⟩

namespace Hinge

/-- Common ingress estimates; `pinch` is a quadratic lower bound,
working also at write. -/
structure Ingress (h : Hy Hinge) : Prop where
  arm_in (i : Hy (Fin 4)) : SharpFace (h.arm (some i))
  center_in : Ev (∀ i, (h.arm (some i)).center = h.mark)
  U_zero : Ev (h.U h.mark = 0)
  U : OnPatch YY h.mark (JetAt (level YY) J 1 h.U)
  pinch : OnPatch YY h.mark (fun x => ‖x - h.mark‖ ^ 2 ≲[level YY] ‖h.U x‖)

structure Logic (h : Hy Hinge) : Prop extends Ingress h where
  arm_out : SharpFace (h.arm none)
  center_out : Ev ((h.arm none).center = h.mark)
  phase_out : Ev ((h.arm none).phase h.mark = 0)
  det : (jacmat h.U h.mark).det ≐[level YY] 1
  offset_zero : Ev (h.offset 0 = 0)
  point_zero : Ev (h.point 0 = h.mark)
  patch_zero : Ev (h.patch 0 = 0)
  left : OnPatch YY h.mark (fun x => Ev (h.point (h.U x) = x))
  right : OnPatch YY 0 (fun u => Ev (h.U (h.point u) = u))
  unpack : OnPatch YY 0 (fun u => Ev ((h.arm none).loc (h.patch u) = h.point u))
  patch_left : OnPatch YY 0 (fun u => Ev (h.U ((h.arm none).loc (h.patch u)) = u))
  patch_right : OnPatch YY 0 (fun z => Ev (h.patch (h.U ((h.arm none).loc z)) = z))
  offset : OnPatch YY 0 (JetAt (level YY) J 1 h.offset)
  patch : OnPatch YY 0 (JetAt (level YY) J 1 h.patch)
  jac : OnPatch YY 0 (JetAt (level YY) (J - 1) 1 h.jac)
  jac_unit : OnPatch YY 0 (fun u => h.jac u ≐[level YY] 1)

structure Writes (h : Hy Hinge) (r : Hy RedFuse) : Prop extends Ingress h where
  signed : Ev (jnorm J (fun x => h.signed x - r.a * r.V x * r.T x) h.mark = 0)
  match_T : Ev (jnorm J (fun x => r.T x - (h.U x 0 + r.V x * r.B x)) h.mark = 0)
  V_zero : Ev (r.V h.mark = 0)
  Y_zero : Ev (r.Y h.mark = 0)
  T_zero : Ev (r.T h.mark = 0)
  B_unit : r.B h.mark ≐[level YY] 1
  a_pos : Ev (0 < r.a)
  a_unit : r.a ≐[level YY] 1
  replace (i : Hy (Fin 4)) :
    (jacmat (fun x => Function.update (h.U x) i (r.V x)) h.mark).det ≐[level YY] 1
  det : (jacmat r.chart h.mark).det ≐[level YY] 1
  V : OnPatch YY h.mark (JetAt (level YY) J 1 r.V)
  Y : OnPatch YY h.mark (JetAt (level YY) J 1 r.Y)
  T : OnPatch YY h.mark (JetAt (level YY) J 1 r.T)
  B : OnPatch YY h.mark (JetAt (level YY) J 1 r.B)

end Hinge

/-! ## Echo -/

private lemma time_add (s t : ℝ) :
    tx (s+t) 0 = tx s 0 + (tx t 0 : V 4) := by rw [← tx_add, add_zero]

namespace Face

variable (f : Face) (s t : ℝ)

/-- Translate forward in time. -/
def echo (f : Face) (s : ℝ) : Face :=
  { f with center := f.center + tx s 0, phase := fun x => f.phase (x - tx s 0) }

lemma echo_zero : f.echo 0 = f := by simp only [echo, tx_zero_zero, add_zero, sub_zero]

lemma echo_add : f.echo (s+t) = (f.echo s).echo t := by
  simp only [echo, time_add, add_assoc, sub_sub, add_comm (tx t 0) (tx s 0)]

lemma center_echo : (f.echo s).center = f.center + tx s 0 := rfl

lemma phase_echo (x : V 4) : (f.echo s).phase (x + tx s 0) = f.phase x := by
  simp only [echo, add_sub_cancel_right]

lemma side_echo : (f.echo s).side = f.side := rfl

lemma pos_echo : (f.echo s).pos = f.pos := rfl

lemma sp_center_echo : sp (f.echo s).center = sp f.center := by
  rw [center_echo, sp_add, sp_tx, add_zero]

lemma uv_echo (x : V 4) : (f.echo s).uv (x + tx s 0) = f.uv x := by
  rw [uv, phase_echo, side_echo, sp_add, sp_tx, add_zero]
  rfl

lemma chart_echo (x : V 4) : (f.echo s).chart (x + tx s 0) = f.chart x := by
  rw [chart, uv_echo, center_echo, Pi.add_apply, Pi.add_apply, add_sub_add_right_eq_sub]
  rfl

lemma loc_echo (z : V 4) : (f.echo s).loc z = f.loc z + tx s 0 := by
  rw [loc, loc, pos_echo, center_echo, Pi.add_apply, tx_zero, ← tx_add, add_zero, add_right_comm]

lemma shift_echo : (f.echo s).shift = f.shift := by
  funext z
  rw [shift, shift, loc_echo, center_echo, add_sub_add_right_eq_sub]

lemma pt_echo (t u : ℝ) (x : V 2) :
    (f.echo s).pt t u x = f.pt t u x + tx s 0 :=
  loc_echo ..

lemma diff_echo (f g : Face) (s : ℝ) : (f.echo s).diff (g.echo s) = f.diff g := by
  funext z
  rw [diff, diff, loc_echo, phase_echo]

lemma complete_echo : (f.echo s).complete = f.complete.echo s := by
  have e (v : V 4) : (f.echo s).chart ((f.echo s).center + v) = f.chart (f.center + v) := by
    rw [center_echo, add_right_comm, chart_echo]
  simp only [complete, e, sp_center_echo]
  rfl

end Face

namespace Hinge

variable (h : Hinge) (s t : ℝ)

def echo (h : Hinge) (s : ℝ) : Hinge :=
  ⟨h.mark + tx s 0, fun i => (h.arm i).echo s⟩

lemma echo_zero : h.echo 0 = h := by simp only [echo, tx_zero_zero, add_zero, Face.echo_zero]

lemma echo_add : h.echo (s+t) = (h.echo s).echo t := by
  simp only [echo, time_add, add_assoc, Face.echo_add]

lemma mark_echo : (h.echo s).mark = h.mark + tx s 0 := rfl

lemma arm_echo (i : Option (Fin 4)) : (h.echo s).arm i = (h.arm i).echo s := rfl

lemma U_echo (x : V 4) : (h.echo s).U (x + tx s 0) = h.U x := by
  funext i
  rw [U, arm_echo, Face.phase_echo, U]

lemma signed_echo (x : V 4) : (h.echo s).signed (x + tx s 0) = h.signed x := by
  simp only [signed, U_echo]

lemma offset_echo : (h.echo s).offset = h.offset := by
  unfold offset
  congr 1
  funext x
  rw [mark_echo, add_right_comm, U_echo]

lemma point_echo (u : V 4) : (h.echo s).point u = h.point u + tx s 0 := by
  rw [point, point, mark_echo, offset_echo, add_right_comm]

lemma patch_echo : (h.echo s).patch = h.patch := by
  funext u
  rw [patch, point_echo, arm_echo, Face.chart_echo, patch]

lemma jac_echo : (h.echo s).jac = h.jac := by
  funext u
  rw [jac, patch_echo, jac]

end Hinge

namespace RedFuse

variable (r : RedFuse) (s t : ℝ)

def echo (r : RedFuse) (s : ℝ) : RedFuse where
  V x := r.V (x - tx s 0)
  Y x := r.Y (x - tx s 0)
  T x := r.T (x - tx s 0)
  B x := r.B (x - tx s 0)
  a := r.a

lemma echo_zero : r.echo 0 = r := by simp only [echo, tx_zero_zero, sub_zero]

lemma echo_add : r.echo (s+t) = (r.echo s).echo t := by
  simp only [echo, time_add, sub_sub, add_comm (tx t 0) (tx s 0)]

lemma V_echo (x : SmoothBranching.V 4) : (r.echo s).V (x + tx s 0) = r.V x := by
  simp only [echo, add_sub_cancel_right]

lemma Y_echo (x : SmoothBranching.V 4) : (r.echo s).Y (x + tx s 0) = r.Y x := by
  simp only [echo, add_sub_cancel_right]

lemma T_echo (x : SmoothBranching.V 4) : (r.echo s).T (x + tx s 0) = r.T x := by
  simp only [echo, add_sub_cancel_right]

lemma B_echo (x : SmoothBranching.V 4) : (r.echo s).B (x + tx s 0) = r.B x := by
  simp only [echo, add_sub_cancel_right]

lemma a_echo : (r.echo s).a = r.a := rfl

lemma chart_echo (x : SmoothBranching.V 4) : (r.echo s).chart (x + tx s 0) = r.chart x := by
  rw [chart, T_echo, V_echo, Y_echo, chart]

end RedFuse

end
end

end OAI.MathematicalPhysics.VacuumCollapse.SmoothBranching.CPU
