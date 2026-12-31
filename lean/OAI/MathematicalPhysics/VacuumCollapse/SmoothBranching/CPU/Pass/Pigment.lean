module

public import OAI.MathematicalPhysics.VacuumCollapse.SmoothBranching.CPU.PassWired
public import OAI.MathematicalPhysics.VacuumCollapse.SmoothBranching.CPU.Pass.FullBVP
public import OAI.MathematicalPhysics.VacuumCollapse.SmoothBranching.CPU.ChBase
public import OAI.MathematicalPhysics.VacuumCollapse.SmoothBranching.EAlg.Reduced.Reduced
public import OAI.MathematicalPhysics.VacuumCollapse.SmoothBranching.Bichar.Contact
public import OAI.MathematicalPhysics.VacuumCollapse.SmoothBranching.Ultra.JetAt

/-!
# Passage pigment

Raw leading matrix near the mark at unit longitudinal frequency, for use
setting the ideal leading data and calibrating the sensors (Ci4, Co).
Here we isolate:

* its identification, up to a nondegenerate constant-order scalar, with the
  ray transport;
* its response to the normalized reader, including a first spatial derivative;
* stability of the leading data under tilt setting.

We formulate the first two on a given bow of rays for the mixed endpoint
problem.
-/

namespace OAI.MathematicalPhysics.VacuumCollapse.SmoothBranching.CPU.Pass

set_option autoImplicit false
@[expose] public section

noncomputable section
open scoped VacuumCollapse.Extensions.Matrix

open Ultra Param

class Pigment where
  raw : Hy (Trial → Span → Aim → Proc)

/-- First transverse perturbation, input or output. -/
def tintAim (src : Bool) (x : ℝ) : Aim :=
  if src then (tx 0 (x • Pi.single 0 1), 0) else (0, tx 0 (tx 0 (x • Pi.single 0 1)))

def tintArg (src : Bool) : Arg :=
  if src then .src 1 else .dst 1

open scoped Matrix.Norms.Elementwise FastInstances FastInstances.Elementwise

sb_fix_matrix

open EAlg.Reduced (decode) in
/-- Response of the phase to metric variation, with our choice of sign
in the complex exponential. -/
def Bow.diffuse (b : Bow) (u m : Fld) (w : Aim) : ℝ :=
  -Bichar.action (fun x => decode (u x)) (fun x => fderiv ℝ decode (u x) (m x))
    (b.l w) (b.start w) (b.r w)

@[upar_def] def pigmentGain : Hy ℝ := 0.03 / Λ

def pigmentResponse (R : Aim → Proc) (b : Bow) (u m : Fld) (w : Aim) : Proc :=
  (1 + Complex.I * (b.diffuse u m w : ℂ)) • R w

/-- Identification of the raw data on a given bow.

The coefficient `c` here is the **clipped** one; `u` is in physical
normalization. -/
structure Visible [Scale] [Pigment] [Ink] (t : Hy Trial) (p : Hy Span) (i : Hy ℤ)
    (b : Hy Bow) (c : Hy Ch.Coeff) (u : Hy Fld) : Prop where
  transport {w : Hy Aim} : ‖w‖ ≺[Budget.level YY] 1 →
    ∃ k : Hy ℂ, ‖k‖ ≐[Budget.level YY] 1 ∧
      Ev (Pigment.raw t p w =
        k • Real.exp (b.l w - b.r w) •
          (WJ.LC.transportHalf c (b.l w) (b.start w) (b.r w)).map Complex.ofReal)
  diffuse {m : Hy Fld} : ReadCost 0 m →
    ∀ w : Hy Aim, ‖w‖ ≺[Budget.level YY] 1 → JetAt sub 3 1 (b.diffuse u m) w
  leading {m : Hy Fld} : ReadCost 0 m →
    ‖Ink.jet t p i m 0 - pigmentResponse (Pigment.raw t p) b u m 0‖ ≲[sub] hh ^ pigmentGain
  first {m : Hy Fld} : ReadCost 0 m → ∀ src : Hy Bool,
    ‖Ink.jet t p i m {tintArg src} -
      deriv (fun x => pigmentResponse (Pigment.raw t p) b u m (tintAim src x)) 0‖ ≲[sub]
      hh ^ pigmentGain

class PigmentOK [Cal.Device] [Cal.Program] [Built] [Pigment] : Prop where
  raw [Scale] {t : Hy Trial} {p : Hy Span} : InkSlot t p →
    ∀ w : Hy Aim, ‖w‖ ≺[Budget.level YY] 1 →
      JetAt sub 3 1 (Pigment.raw t p) w
  stable [Scale] {t u : Hy Trial} {p : Hy Span} : InkSlot t p → InkSlot u p →
    Ev (t.Twist u (hh ^ (0.98 : ℝ))) →
      ∀ w : Hy Aim, ‖w‖ ≺[Budget.level YY] 1 →
        JetAt sub 1 (hh ^ (0.1 : ℝ)) (Pigment.raw t p - Pigment.raw u p) w

end
end

end OAI.MathematicalPhysics.VacuumCollapse.SmoothBranching.CPU.Pass
