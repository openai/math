module

public import OAI.MathematicalPhysics.VacuumCollapse.SmoothBranching.CPU.Bridge.ShellAPI

/-!
# The join corrections (Cl3)

Companions to the low tables. `sale` corrects for a launch pulse and `grab`
corrects for switching on the receiving field. Both are *before* multiplying
by servo or page data. Up to an error smaller than the replay tolerance, the
only defect in their equations is the *same* amplitude `defect` times the
obstruction tabulated for that column. Thus the defects will cancel in a sum.

`ramp` and both corrections have exact endpoint properties even on bad inputs.
This is to help localize arguments with replay fields.

Instances and assembly: just as for the low tables we work prior even to
designing the row programs. E.g. a job concerns a lane, not its payload.
In estimates the corrections use absolute time. They won't need execution.
-/

namespace OAI.MathematicalPhysics.VacuumCollapse.SmoothBranching.CPU.Bridge

set_option autoImplicit false
set_option genSizeOf false
set_option genInjectivity false

@[expose] public section
noncomputable section

open Ultra Param Weyl Cal Low

/-- Join data at one write. -/
structure Coupons where
  sale : Lane → Fld → ℝ → Shot
  grab : Low.Pair → ℝ → Shell
  defect : ℝ → Shell
  ramp : ℝ → ℝ

variable [Device]

def clipped : Hy (ℤ → Coupons → Prop) := fun i c =>
  (∀ t, t ≤ start i - 2 → c.ramp t = 0) ∧
  (∀ t, start i ≤ t → c.ramp t = 1) ∧
  ∀ t ∉ Set.Icc (start i - 2) (stop i),
    (∀ l m, c.sale l m t = 0) ∧ ∀ v, c.grab v t = 0

variable [Playback] [Motor]

/-- Check the correction in the differential equation (written plate, stack origin). -/
def joinOp {n : Type} [Fintype n] : Hy (ℤ → Fld → (ℝ → Word n) → ℝ → Word n) :=
  fun i m =>
    let s := cal.labelStack i
    induce s (origin i) (symbols s m)

def joinComm : Hy (ℤ → Low.Pair → (ℝ → ℝ) → ℝ → Shell) :=
  fun i v χ t =>
    let H := head (cal.labelStack i) (origin i) v
    joinOp i v.1 (fun u => χ u • H u) t - χ t • joinOp i v.1 H t

structure Patch [Scale] {n : Type} [Fintype n]
    (i : Hy ℤ) (m : Hy Fld) (x y : Hy (ℝ → Word n)) : Prop where
  depth : Ev (∀ t, (x t).depth ≤ colDepth)
  jet (t : Hy ℝ) : Jet 2 0 (-20) x t
  error (t : Hy ℝ) : Ev (t ∈ Set.Icc (start i - 3) (stop i + 1)) →
    ‖joinOp i m x t - y t‖ ≲[sub] hh ^ (1.96 * (A : ℝ))

variable [Pulse] [Tables]

structure CouponsOk [Scale] (i : Hy ℤ) (c : Hy Coupons) : Prop where
  ramp (t : Hy ℝ) : Jet 2 0 0 c.ramp t
  defect (t : Hy ℝ) : Jet 2 0 (-2) c.defect t
  depth : Ev (∀ t, (c.defect t).depth = 0)
  sale (l : Hy Lane) (m : Hy Fld) :
    Job i l → Reads i l ((A : ℝ) - 100) m →
    Patch i m (c.sale l m)
      (fun t => Pulse.nom i l t + Pulse.var i l m t - c.defect t * (send0 i l + send1 i l m))
  grab (v : Hy Low.Pair) :
    ReadsHere i ((A : ℝ) - 100) v →
    Ev (∀ t ∈ Set.Icc (start i - 4) (stop i + 2),
      (v.2 t).On (high (cal.labelStack i) (-1.1))) →
    Patch i v.1 (c.grab v)
      (fun t => joinComm i v c.ramp t - c.defect t * (recv0 i + recv1 i v))

class Joined : Prop where
  existsCoupons :
    ∃ c : Hy (ℤ → Coupons),
      Ev (∀ i, clipped i (c i)) ∧
      ∀ [Scale], ∀ i : Hy ℤ, AliveStack i → CouponsOk i (c i)

end
end

end OAI.MathematicalPhysics.VacuumCollapse.SmoothBranching.CPU.Bridge
