module

public import OAI.MathematicalPhysics.VacuumCollapse.StableAttractors.FourthInteriorSlots
public import OAI.MathematicalPhysics.VacuumCollapse.StableAttractors.Ep.FourthInteriorCore
public import OAI.MathematicalPhysics.VacuumCollapse.StableAttractors.Ep.ThirdWedgeWorld
public import OAI.MathematicalPhysics.VacuumCollapse.StableAttractors.EpochLadder
public import OAI.MathematicalPhysics.VacuumCollapse.StableAttractors.Accelerate

/-!
# Inversion interface

We separate out the common argument by which

* a **parametrix** (with cost control sufficient to iterate),
* **forward** properties (including modulation with very slowly varying
  multipliers and the ability to sharpen caps), and
* in the nominal case an **anchor** for uniqueness,

suffice for inversion, *with costs and prefix uniqueness*.
See EInvert. The common argument is in Interior.Solve.

These are intermediate interfaces internal to Interior.
-/

namespace OAI.MathematicalPhysics.VacuumCollapse.StableAttractors.Fourth.I

set_option autoImplicit false
open scoped Accelerate

@[expose] public section
noncomputable section

open Ep (K Weight eps0 χ State SView)

variable [Epoch]

/-- Geometric assumptions in force. -/
class Ground : Prop where
  wedges : Ep.Wedges

namespace Job

/-- State for this job. -/
abbrev St (j : Job) := State j.Idx

/-- Operator we need to invert. On both rough problems it's just
the identity on the two discrete streams. -/
def L [Cur] : (j : Job) → j.St → j.St
  | .nominal => Ep.nominal
  | .red => fun u => (Ep.law.linF Ep.gStar u.h, u.F, u.M)
  | .c => fun u => (Ep.law.cF Ep.gStar u.h, u.F, u.M)

/-- Highest cap for inverse bounds. -/
def limit (j : Job) := if j.rough then Epoch.big 600000 else (1 : ℝ)

/-- Highest cap allowed for testing uniqueness etc. -/
def top (j : Job) := j.limit + 1

/-- Loss we can afford. -/
def loss (j : Job) := if j.rough then 0.001 * Ep.b else 2.07 * Ep.b

/-- Loss at the cheapest width. -/
def base (j : Job) := if j.rough then 0.0001 else 2.07 * Ep.b

def Range (j : Job) (x : ℝ) := eps0 ≤ x ∧ x ≤ j.limit

/-- Budget g for solutions at cap x (above cost of right hand side). -/
def Budget (j : Job) (x g : ℝ) :=
  j.Range x ∧ (g = j.loss ∨ x = eps0 ∧ g = j.base)

end Job

/-- Full test domain here. -/
abbrev zone (γ : ℋ ℝ) := fullS 20 γ

/-- Through t. -/
abbrev zoneT (γ : ℋ ℝ) (t : ℋ ℝ) := (zone γ).through t

/-- Optional requirement to start after a particular time.
Allowed on rough jobs only. -/
structure Start (j : Job) where
  ret : Bool := false
  time : ℋ ℝ := 0
  ok : ret → j.rough := by intro h; cases h

/-- Start condition on the state. -/
def Start.Ok {j : Job} (a : Start j) (γ : ℋ ℝ) (u : ℋ j.St) :=
  a.ret → (zoneT γ a.time).Null u

/-- Parametrix on the working cylinder. Solve up to a debt of small cap
(so we can *restart* the solve on this error and obtain a contracting price),
plus a wide-cap error to arbitrary accuracy. Budget includes a special rate
`j.base` for cap `eps0`, used on these restarts.

We also need a retarded form in rough problems, preserving zero (in powers)
through any given time. -/
def Parametrix (j : Job) (γ : ℋ ℝ) : Prop :=
  ∀ (a : Start j) {x g : ℝ}, j.Budget x g →
    ∀ {f : ℋ j.St} {c : ℝ},
      (zone γ).Band j.order x c f → a.Ok γ f →
      ∀ N : ℝ, ∃ u d : ℋ j.St,
        ((zone γ).Band j.order (x + χ) (c + g) u ∧ a.Ok γ u) ∧
        ((zone γ).Band j.order eps0 (c + g - j.base - 0.001) d ∧ a.Ok γ d) ∧
        (zone γ).Band j.order (x + χ) N (f - j.L u - d)

/-- Algebra of the forward operator (and cap sharpening).
In bounded cap widths, commutation with modulation gives an effective
continuity of kernel membership when changing exponential weights. -/
structure Forward (j : Job) (γ : ℋ ℝ) : Prop where
  band {x c : ℝ} {u : ℋ j.St} :
    eps0 ≤ x → x ≤ j.top →
    (zone γ).Band j.order x c u →
    (zone γ).Band j.order x (c + 0.001 * Ep.b) (j.L u)

  add {u v : ℋ j.St} :
    (zone γ).Cap j.top u → (zone γ).Cap j.top v →
    (zone γ).Null (j.L (u + v) - (j.L u + j.L v))

  modulate {γ' : ℋ ℝ} {m : ℋ (ℝ → ℝ)} {u : ℋ j.St} :
    Weight γ' → Ep.Modulator (γ' - γ) m → (zone γ).Cap j.top u →
    (zone γ').Null (j.L (Ep.modState m u) - Ep.modState m (j.L u))

  past {t : ℋ ℝ} {u : ℋ j.St} :
    (zone γ).Cap j.top u →
    (zoneT γ t).Null u → (zoneT γ t).Null (j.L u)

  sharp {x : ℝ} {u : ℋ j.St} :
    eps0 ≤ x → (zone γ).Cap j.top u →
    (zone γ).Cap x (j.L u) → (zone γ).Cap x u

  sharp_past {x : ℝ} {t : ℋ ℝ} {u : ℋ j.St} :
    eps0 ≤ x → (zone γ).Cap j.top u →
    (zoneT γ t).Cap x (j.L u) → (zoneT γ t).Cap x u

  /-- Additional prefix compatibility in rough problems, where we want to
  transfer results even to data with only prefix tests. -/
  agree : j.rough → ∀ {t : ℋ ℝ} {u v : ℋ j.St},
    (zoneT γ t).Cap j.top u →
    (zoneT γ t).Null (u - v) → (zoneT γ t).Null (j.L u - j.L v)

/-- Shift compatibility of the nominal operator. -/
def ForwardShift : Prop :=
  ∀ {u : ℋ Ep.XState}, Ep.engineV.Cap 1 u → ∀ k : ℋ ℤ,
    Ep.engineV.Null (Ep.nominal (Ep.shiftState k u) - Ep.shiftState k (Ep.nominal u))

/-- Principal input for inversion, at one rate. In the nominal problem we
use readiness at multiple rates, an anchor and (for synchronization) shift
compatibility. -/
structure Ready (j : Job) (γ : ℋ ℝ) : Prop extends Weight γ, Forward j γ where
  param : Parametrix j γ

/-- Uniqueness through each endpoint (among globally controlled histories). -/
def prefixUnique (j : Job) (γ : ℋ ℝ) : Prop :=
  ∀ (t : ℋ ℝ) {u : ℋ j.St}, (zone γ).Cap j.top u →
    (zoneT γ t).Null (j.L u) → (zoneT γ t).Null u

/-- Anchor for continuity in weight. -/
def Anchor : Prop := ∃ γ : ℋ ℝ, Weight γ ∧ prefixUnique .nominal γ

end
end

end OAI.MathematicalPhysics.VacuumCollapse.StableAttractors.Fourth.I
