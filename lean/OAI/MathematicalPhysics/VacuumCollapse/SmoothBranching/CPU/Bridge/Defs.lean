module

public import OAI.MathematicalPhysics.VacuumCollapse.SmoothBranching.CPU.Bridge.Base
public import OAI.MathematicalPhysics.VacuumCollapse.SmoothBranching.CPU.Low.Defs
public import OAI.MathematicalPhysics.VacuumCollapse.SmoothBranching.CPU.CodeCalendarAlive

/-!
# Actual replay launches (Cl2.2, Cl2.3)

Terms linearized in the low field are retained. We do not take a quotient
of operators by negligible ones or use formal series in this part; all
words are finite and use literal Weyl composition. We close the replay
argument at fixed precision, so in particular we will not have to argue
that these definitions descend to any quotient.

Two origins are in use:

* The servo uses a **stack origin** — one per writing job, to be precise
  the *destination's* stack origin. (It helps to think of the stack as
  a container of pages covering a time span in the **future**.)
* The echoed tape messages use **page origins**, one per cycle.

This leads to changes of comoving representation where a scale (operator
conjugation by dilation) and/or TT rotation is taken on the message
operator. Our actual sending formulas are already written with page
origin.

Until integration into the signal solver these fields need not be
smooth. Continuity and bounds are proven where needed.
-/

namespace OAI.MathematicalPhysics.VacuumCollapse.SmoothBranching.CPU.Bridge

set_option autoImplicit false
@[expose] public section
noncomputable section

open Ultra Param Weyl Cal Low
open scoped Matrix.Norms.Elementwise

section
variable [Playback]

/-- The argument Δ on these functions is the time difference origin minus now. -/
def lam : Hy (Plate → ℝ → ℝ) :=
  fun s Δ => Real.exp (Δ * (rates s).κ)

/-- Amplitude factor. -/
def vol : Hy (Plate → ℝ → ℝ) :=
  fun s Δ => lam s Δ ^ (-(rates s).m)

/-- Log dilations (for `scale`, `dilate`). -/
def shift : Hy (Plate → ℝ → V 3) :=
  fun s Δ => Δ • (rates s).speed

end

/-- Longitudinal derivative. -/
def Dz : WOp EAlg.SymIx EAlg.SymIx := WOp.letter _ (Mono.D 0)

section
variable [Playback] [RedRead]

/-- Slow projection, in coordinates of a fixed origin `t₀`. -/
def proj : Hy (Plate → ℝ → ℝ → Matrix TT EAlg.SymIx ℝ) :=
  fun s t₀ t => (rates s).rot (t₀ - t) * RedRead.slow s t

variable {n : Type} [Fintype n]

/-- Evaluate a comoving packet (Cl2.2). -/
def packet : Hy (Plate → ℝ → (ℝ → Word n) → Profile n → Fld) :=
  fun s t₀ P f x =>
    let t := x 0
    let y := sp (RedRead.unchart s x)
    let z := (rates s).dil (t₀ - t) * y
    (RedRead.cut s y * vol s (t₀ - t)) • ((P t).act f z)

/-- The same, restoring equation normalization on the input. -/
def signal : Hy (Plate → ℝ → (ℝ → Word n) → Profile n → Fld) :=
  fun s t₀ P =>
    packet s t₀ (fun t => (RedRead.mixed s t * lam s (t₀ - t)) • (Dz * P t))

end
variable [Device] [Playback]

def pageK : Hy (ℤ → ℤ → ℝ → ℝ) :=
  fun i p t => lam (cal.labelStack i) (cal.time p - t)

/-- Writing pitch (frequency exponent) of a page. -/
def PageExp [Scale] (i p : Hy ℤ) (q : Hy ℝ) :=
  Std YY q ∧ pageK i p (start i) ≐[sub] hh ^ (-q)

variable [RedRead] [Low.Program] [Pulse]

/-- One write, one page. -/
def source : Hy (ℤ → Lane → ℤ → Fld → Fld) :=
  fun i l p n =>
    let s := cal.labelStack i
    let t₀ := cal.time p
    signal s t₀ (fun t => (Pulse.nom i l t + Pulse.var i l n t).scale
      (shift s (t₀ - origin i))) (scalar i l p)

/-- Source field actually sent (launches in the replay band).
The input is the smooth perturbation, as for the wave coefficients. -/
def launch : Hy (Fld → Fld) :=
  fun n x =>
    let i := cal.stackOfCycle (cal.cycle (x 0))
    ∑ l ∈ active, ∑ p ∈ pages (dest i), source i l p n x

attribute [irreducible] launch source signal packet

end
end

end OAI.MathematicalPhysics.VacuumCollapse.SmoothBranching.CPU.Bridge
