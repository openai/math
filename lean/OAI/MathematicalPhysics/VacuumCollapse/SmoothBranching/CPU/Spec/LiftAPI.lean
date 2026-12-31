module

public import OAI.MathematicalPhysics.VacuumCollapse.SmoothBranching.CPU.Spec.Ports
public import OAI.MathematicalPhysics.VacuumCollapse.SmoothBranching.CPU.ModelRuntime
public import OAI.MathematicalPhysics.VacuumCollapse.SmoothBranching.CPU.CkMapAPI

/-!
# From array signals to actual fields and their passages

Contracts for the rendering maps of Ports (Cm3, Cm6).
-/

namespace OAI.MathematicalPhysics.VacuumCollapse.SmoothBranching.CPU.Spec

set_option autoImplicit false

@[expose] public section

open Ultra Param Cal Code
open Ribbons (mark)

variable [Device] [Built] [Annual] [Schedule] [Ribbons] [Drum] [Cabinet] [Signals]

/-- Lifting band-limited array data at its native price and angle. -/
class LiftAPI : Prop where
  lift_ball {p : Hy ℝ} (hp : Std YY p) {f : Hy Arr} (hf : ArrBall p f) :
    SignalBall p (lift f)
  lift_eq [Scale] {p : Hy ℝ} (hp : Std YY p) {f : Hy Arr} (hf : ArrBall p f)
    {g : Hy Gate} {i : Hy ℤ} (h : StampOn .logic g i)
    {x : Hy (V 4)} (hx : Mic 0 (mark g i) x) (j : Fin 4) :
    Ev (lift f j x = render g i f j x)
  lit [Scale] {p : Hy ℝ} (hp : Std YY p) {f : Hy Arr} (hf : ArrBall p f)
    {g : Hy Gate} {i : Hy ℤ} (h : Stamp g i) (j : Fin 4) :
    Lit g i j (lift f j)

/-- An actual passage on the schedule agrees with updating in the
spectral model, to better than the tolerance needed to transfer the
solution. The write case includes the extra envelope gain. -/
class Intertwine : Prop where
  agree [Scale] {n : Hy Fld} (hn : ValidN n)
    {f : Hy Arr} (hf : ArrBall 0 f)
    {s : Shelf} {g : Hy Gate} {i : Hy ℤ} (h : StampOn s g i)
    {x : Hy (V 4)} (hx : Mic σ0 (mark g i) x)
    (j : Fin 4) {b : Hy ℝ}
    (hb : Ev (b = 0) ∨ (s = .write ∧ EnvTag j ((inFace g i j).phase x) b)) :
    ‖qSched n s (lift f) j x - render g i (update n f) j x‖
      ≲[sub] hh ^ (1.97 * (A : ℝ) + b)

end

end OAI.MathematicalPhysics.VacuumCollapse.SmoothBranching.CPU.Spec
