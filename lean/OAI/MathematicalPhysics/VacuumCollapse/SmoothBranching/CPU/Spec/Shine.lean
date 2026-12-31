module

public import OAI.MathematicalPhysics.VacuumCollapse.SmoothBranching.CPU.Spec.Pilot
public import OAI.MathematicalPhysics.VacuumCollapse.SmoothBranching.Code.CPUModelSlots
public import OAI.MathematicalPhysics.VacuumCollapse.SmoothBranching.CPU.Spec.Shape
public import OAI.MathematicalPhysics.VacuumCollapse.SmoothBranching.CPU.Pass.Paint
public import OAI.MathematicalPhysics.VacuumCollapse.SmoothBranching.CPU.Quad.Kernel
public import OAI.MathematicalPhysics.VacuumCollapse.SmoothBranching.CPU.RibbonHinge

/-!
# Principal coefficient of a wire

The compiler's polarized kernel rule after suppressing envelope trains,
keeping leading terms only. On a sensor wire even the first moment at the
sensor is kept. The sensor is the link after `testSlot`; below we merge
the matrices of that span and the next one (even on plain wires).

Summed over route choices, the rule implements a scalar leading coefficient
and gate normalization (Co). For ordinary wires this statement is at zero
reader. For dark sensors we get instead a factor times *the same* leading
coefficient, to sharp order.
-/

namespace OAI.MathematicalPhysics.VacuumCollapse.SmoothBranching.CPU.Spec

set_option autoImplicit false

@[expose] public section

noncomputable section

open Ultra Param Cal Code EAlg Stab Pass Matrix

namespace Shine

def key (c : Chan) : Ten ℂ :=
  if c.2 = 0 then Pi.single c.1 1 else 0

/-- Apply the first n span matrices to the gate output. -/
def feed (f : ℕ → Proc) (x : Ten ℂ) : ℕ → Ten ℂ
  | 0 => x
  | n+1 => f n *ᵥ feed f x n

variable [UIdx] [Bench] [Stock] [Colors] [Scope]

/-- Scalar from Fourier normalization, sender vs. destination wavelength,
and change of variables from output chart to four incoming labels. -/
def gamma (t : Trial) (g : Gate) : ℝ :=
  (t.wave g.bank / t.wave g.outBank) ^ (4*a+2) * (2*Real.pi)^3 *
    (Colors.hinge (factory t.req) g 0).jac 0

def first (t : Trial) (g : Gate) (a : Input) : Ten ℂ :=
  (gamma t g : ℂ) • Quad.kick (factory t.req) g (fun j => key (a j))

variable [Device] [Annual] [Built] [Pulp] [Ink]

def roundAt (w : Wire) (i : ℤ) (y k : ℕ) : ℤ :=
  i + k * (cal.slip (w.src.nextY y) : ℤ)

def tilt (p : Route) (i : ℤ) (k : ℕ) : ℝ × ℝ :=
  (actual (cal.label i)).tilt (layout.link p k)

def weight (p : Route) (i : ℤ) (n : ℕ) : ℂ :=
  ∏ k ∈ Finset.range n with k ≠ layout.testSlot p.wire,
    Pulp.mass (tilt p i k)

def row (p : Route) (i : ℤ) (y : ℕ) (m : Fld) (k : ℕ) :=
  Ink.jet (actual (cal.label i)) (layout.span p k) (roundAt p.wire i y k) m

def probe (p : Route) (i : ℤ) (y : ℕ) (m : Fld) : Proc :=
  let k := layout.testSlot p.wire
  let f := row p i y m
  f (k+1) {.src 1} * f k 0 + f (k+1) 0 * f k {.dst 1}

def joint (p : Route) (i : ℤ) (y : ℕ) (m : Fld) : Proc :=
  let k := layout.testSlot p.wire
  let t := tilt p i k
  Pulp.mass t • (row p i y m (k+1) 0 * row p i y m k 0) +
    if layout.sensed p.wire.dst then
      (↑(cal.h (p.wire.src.nextY y) ^ ι) * Pulp.lever t) • probe p i y m
    else 0

def step (p : Route) (i : ℤ) (y : ℕ) (m : Fld) (n : ℕ) : Proc :=
  if n = layout.testSlot p.wire then joint p i y m
  else if n = layout.testSlot p.wire + 1 then 1
  else row p i y m n 0

def response (w : Wire) (i : ℤ) (y : ℕ) (m : Fld) (a : Input) : Ten ℂ :=
  ∑ b, weight ⟨w,b⟩ i (layout.len w - 1) •
    feed (step ⟨w,b⟩ i y m) (first (actual (cal.label i)) w.src a) (layout.len w)

def control [Pilot] (w : Wire) (i : ℤ) (y : ℕ) (a : Input) : Ten ℂ :=
  (coeff w * joinCoeff i w.src a) • tagVec (arrive w i y) w.dst

def factor [Paint] [Shapes] (w : Wire) (i : ℤ) (y : ℕ) (m : Fld) : ℂ :=
  ↑(cal.h (w.src.nextY y) ^ ι) *
    (Complex.I * ratio *
     Paint.sensor (actual (cal.label i)) w.dst.gate (roundAt w i y (layout.testSlot w + 1)) m)

end Shine

open Shine

class ShineOK [Built] [Device] [Bench] [Stock] [Scope] [Colors] [Annual]
    [Schedule] [Ink] [Paint] [Pulp] [Shapes] [Pilot] : Prop where
  ordinary [Scale] {w : Hy Wire} {i : Hy ℤ} {y : Hy ℕ} :
    Send w i y → Ev (layout.sensed w.dst = false) → ∀ a : Hy Input,
      ‖response w i y 0 a - control w i y a‖ ≲[sub] hh ^ (0.8*ι)
  darkMass [Scale] {p : Hy Route} {i : Hy ℤ} {y : Hy ℕ} :
    Send p.wire i y → Ev (layout.sensed p.wire.dst = true) →
      ‖Pulp.mass (tilt p i (layout.testSlot p.wire))‖ ≲[sub] hh ^ ι
  dark [Scale] {w : Hy Wire} {i : Hy ℤ} {y : Hy ℕ} :
    Send w i y → Ev (layout.sensed w.dst = true) →
    ∀ {m : Hy Fld}, ReadCost (0.4*ι) m → ∀ a : Hy Input,
      ‖response w i y m a - factor w i y m • control w i y a‖ ≲[sub] hh ^ (1.8*ι)

end
end

end OAI.MathematicalPhysics.VacuumCollapse.SmoothBranching.CPU.Spec
