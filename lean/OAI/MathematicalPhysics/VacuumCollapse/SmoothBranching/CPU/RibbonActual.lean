module

public import OAI.MathematicalPhysics.VacuumCollapse.SmoothBranching.CPU.RibbonColors

/-!
# Actual Ribbon binding

The charts used on an actual calendar. `RibbonsOK`:

* Actual socket, gate and lens laws by cycle (parallel to `ColorsOK`,
  see `Binding` in `Colors`).
* Marked phase jets are exactly those on the plate's clean ticket,
  and the actual faces are `SoftFace`s.
* Faces still compare with those from nearby trials.

Typically use `RibbonsOK.sharp hi` or `RibbonsOK.focused hi`
where `hi : AliveCycle i`. `RibbonsOK.timing` works at all cycles.
-/

namespace OAI.MathematicalPhysics.VacuumCollapse.SmoothBranching.CPU

set_option autoImplicit false
@[expose] public section
noncomputable section

open Code Stab Ultra Param
open Hb (Socket)
open Ribbons
open scoped FastInstances FastInstances.Normed

set_option genSizeOf false
set_option genInjectivity false

variable [Built] [Cal.Device] [Cal.Program] [Bench] [Stock] [Colors] [Annual] [Ribbons]

/-- Red references are clean (possibly just finite order). -/
def Ribbons.red : Hy (Gate → ℤ → RedFuse) :=
  fun g i => Colors.red (ticket (cal.label i)) g i

/-- Agreement of logic inverse hinge chart jets at zero. -/
structure Hinge.Jets (h h₀ : Hy Hinge) : Prop where
  offset : Ev (jnorm J (h.offset - h₀.offset) 0 = 0)
  patch : Ev (jnorm J (h.patch - h₀.patch) 0 = 0)
  jac : Ev (jnorm (J-1) (h.jac - h₀.jac) 0 = 0)

class RibbonsOK : Prop where
  timing : Binding.Timing cut mark
  clean_mark : Ev (∀ g i, mark g i = Colors.mark (ticket (cal.label i)) g i)
  clean_center : Ev (∀ x i, (cut x i).center = (Colors.face (ticket (cal.label i)) x i).center)
  clean_side : Ev (∀ x i, (cut x i).side = (Colors.face (ticket (cal.label i)) x i).side)
  sharp [Scale] {i : Hy ℤ} (hi : AliveCycle i) :
    Binding.Sharp cut hinge red i
  focused [Scale] {i : Hy ℤ} (hi : AliveCycle i) :
    Binding.Focused (actual (cal.label i)) cut hinge i
  jets [Scale] {i : Hy ℤ} (hi : AliveCycle i) {g : Hy Gate} (hg : Ev (g ∈ circuit.emitters)) :
    Hinge.Jets (hinge g i) (Colors.hinge (ticket (cal.label i)) g i)
  soft [Scale] {i : Hy ℤ} (hi : AliveCycle i)
      {x : Hy Socket} (hx : Ev (x ∈ circuit.sockets)) : SoftFace (cut x i)
  phase [Scale] {i : Hy ℤ} (hi : AliveCycle i) : Ev (∀ x ∈ circuit.sockets,
    jnorm J ((cut x i).phase - (Colors.face (ticket (cal.label i)) x i).phase)
      (cut x i).center = 0)
  normal [Scale] {i : Hy ℤ} (hi : AliveCycle i) : Ev (∀ x ∈ circuit.sockets,
    (cut x i).normal = (Colors.face (ticket (cal.label i)) x i).normal)
  near [Scale] {i : Hy ℤ} (hi : AliveCycle i)
      {x : Hy Socket} (hx : Ev (x ∈ circuit.sockets)) :
    NearFace (cut x i) (Colors.face (ticket (cal.label i)) x i) (400 * A)
  near_close [Scale] {i : Hy ℤ} (hi : AliveCycle i) {t : Hy Trial}
      (ht : Trial.Live t) (e : Trial.Close (actual (cal.label i)) t)
      {x : Hy Socket} (hx : Ev (x ∈ circuit.sockets)) :
    NearFace (cut x i) (Colors.face (factory t.req) x i) (300 * A)

namespace RibbonsOK
variable [RibbonsOK] [AnnualOK] [Scale] {i : Hy ℤ}

lemma near_plate (hi : AliveCycle i) {p : Hy Plate} (hp : AlivePlate p)
    (e : Ev (cal.Adj (cal.label i) p)) {x : Hy Socket} (hx : Ev (x ∈ circuit.sockets)) :
    NearFace (cut x i) (Colors.face (ticket p) x i) (300 * A) :=
  near_close hi hp.live (hi.plate.close hp e) hx

lemma near_cycle [Cal.DeviceOK] (hi : AliveCycle i) {j : Hy ℤ} (e : (j : ℝ) - i ≲[powb] 1)
    {x : Hy Socket} (hx : Ev (x ∈ circuit.sockets)) :
    NearFace (cut x i) (Colors.face (ticket (cal.label j)) x i) (300 * A) :=
  near_plate hi (hi.shift e).plate (hi.year.adj e) hx

end RibbonsOK

end
end

end OAI.MathematicalPhysics.VacuumCollapse.SmoothBranching.CPU
