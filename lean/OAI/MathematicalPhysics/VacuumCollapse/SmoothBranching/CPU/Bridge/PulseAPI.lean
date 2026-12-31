module

public import OAI.MathematicalPhysics.VacuumCollapse.SmoothBranching.CPU.Bridge.Defs

/-!
# Pulse contract (Cl2.3, Cg)

On a nominal column and its first variation:

* Upper bounds on cost of the coefficients in the sense of bounds on
  their magnitude (i.e. lower bounds for the cost exponent). Ordinary and
  dark lane budgets are different.
* A more precise price on the integrated slow projection. This is not
  necessarily the final test on the lane — transporting through positive
  weight terms can make corrections.
* Depth bounds. The contract doesn't require a particular raw
  implementation of the linear extension on inputs outside the read class.
-/

namespace OAI.MathematicalPhysics.VacuumCollapse.SmoothBranching.CPU.Bridge

set_option autoImplicit false
@[expose] public section
noncomputable section

open Ultra Param Weyl Cal Low
open scoped Matrix.Norms.Elementwise

variable [Device] [Playback] [RedRead]

/-- Charge matrix by coefficient. -/
def charge : Hy (ℤ → (ℝ → Shot) → Mono → Matrix TT Unit ℝ) :=
  fun i p z =>
    ∫ t in start i..stop i, proj (cal.labelStack i) (origin i) t * (p t).coeff z

/-- The constant column pointing along one receiving axis. -/
def column (U : Matrix TT TT ℝ) (l : Lane) : WOp TT Unit :=
  WOp.C (Matrix.of fun i _ => U i l.a)

variable [Pulse]

def nomPrice : Hy (Lane → ℝ) := fun l =>
  if l.2 = none then 0 else 1 + 10 * q0

def varPrice : Hy (Lane → ℝ) := fun l =>
  if l.2 = none then -1 - q0 / 10 else 0

/-- Crude support/jet bounds. The price here ignores the pulse width. -/
structure Fires [Scale] (i : Hy ℤ) (l : Hy Lane) (price : Hy ℝ) (p : Hy (ℝ → Shot)) : Prop where
  depth (t : Hy ℝ) : Ev ((p t).depth ≤ pulseDepth)
  jet (t : Hy ℝ) : Jet pulseJets ρ (price - ρ) p t
  pin {t : Hy ℝ} : Ev (p t ≠ 0) → Mic ρ (Pulse.mark i l 0) t

variable [Meter]

/-- Axis conditions. -/
structure Directed [Scale] (i : Hy ℤ) (U : Hy (Matrix TT TT ℝ)) : Prop where
  ordinary {l : Hy Lane} : Job i l → Ev (l.2 = none) →
    ∀ z : Hy Mono,
      ‖charge i (Pulse.nom i l) z - (column U l).coeff z‖ ≲[sub] hh ^ (10 * q0)
  dark {l : Hy Lane} : Job i l → Ev (l.2 ≠ none) →
    ∀ n : Hy Fld, Reads i l (-q0) n → ∀ z : Hy Mono,
      ‖charge i (Pulse.var i l n) z - hear i l n • (column U l).coeff z‖ ≲[sub] hh ^ (10 * q0)

/-- Column acceptance tests for replay and servo preparation. -/
class PulseOk : Prop where
  cycle [Scale] {i : Hy ℤ} {l : Hy Lane} :
    Job i l → ∀ t : Hy ℝ, Mic 0 (Pulse.mark i l 0) t → Ev (cal.cycle t = cal.write i)
  separate [Scale] {i : Hy ℤ} {l l' : Hy Lane} :
    Job i l → Job i l' → Mic 0 (Pulse.mark i l 0) (Pulse.mark i l' 0) → Ev (l = l')
  center [Scale] {i : Hy ℤ} {l : Hy Lane} :
    Job i l →
      Ev (Pulse.mark i l = RedRead.chart (cal.labelStack i) (tx (Pulse.mark i l 0) 0))
  nom [Scale] {i : Hy ℤ} {l : Hy Lane} :
    Job i l → Fires i l (nomPrice l) (Pulse.nom i l)
  var [Scale] {i : Hy ℤ} {l : Hy Lane} :
    Job i l → ∀ n : Hy Fld, Reads i l 0 n →
      Fires i l (varPrice l) (Pulse.var i l n)
  axes [Scale] {i : Hy ℤ} : AliveStack i →
    ∃ U V : Hy (Matrix TT TT ℝ), Lim ‖U‖ ∧ Lim ‖V‖ ∧ Ev (V * U = 1) ∧ Directed i U

end
end

end OAI.MathematicalPhysics.VacuumCollapse.SmoothBranching.CPU.Bridge
