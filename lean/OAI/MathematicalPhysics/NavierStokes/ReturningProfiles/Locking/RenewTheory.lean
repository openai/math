module

public import OAI.MathematicalPhysics.NavierStokes.StableCascade.PhysicalCascade.Score.Lapse
public import OAI.MathematicalPhysics.NavierStokes.ReturningProfiles.Locking.Bond

/-!
# Residuals and measurements on two histories (Paper V §§14–15)

Below history level. Take the whole record **for one slot**, from birth through
all displayed ages. Include physical velocity in each snapshot; for residual
renewal we need rather little about its dynamics, but in particular we
need an accurate bill for the *change in* its step defect.
-/

open OAI.Analysis.AsymptoticField.SeparatedParameters OAI.Analysis.Calculus.JetBounds
open OAI.Analysis.IncompressibleFlow OAI.Analysis.VectorCalculus
open OAI.MathematicalPhysics.NavierStokes.StableCascade
open PhysicalCascade
open scoped OAI.Analysis.AsymptoticField.Hyperfinite OAI.Analysis.NormEstimates

@[expose] public noncomputable section
namespace OAI.MathematicalPhysics.NavierStokes.ReturningProfiles.Locking

open Analysis.AsymptoticField Set ReturningProfiles StableCascade.Calendar
open scoped Analysis.VectorCalculus.FastVector

variable [Scale] [Params] [Calendar] [Almanac] [Markers] [Cinema]

structure Chronicle where
  film : Film
  u : ℕ → ℕ → Flow

namespace Chronicle

variable (c : Chronicle)

/-- Vorticity residual. -/
def y (a j : ℕ) : Flow := (c.film a j).error (c.u a j)

/-- Velocity residual, priced on the work area at consuming steps. -/
def mismatch (i a j : ℕ) : Flow := c.u a j - (c.film a j).inner i a

/-- Euler step defect of the physical curl in slot coordinates. -/
def stepError (p : GeoBudget) (a j : ℕ) : Flow :=
  Cubature.defect p.ν (c.film a j).duration (c.u a j) (curl (c.u a j)) (curl (c.u a (j + 1)))

/-- Issue: exact tie on curl; surviving report is the part not sent. -/
structure Sends (i : ℕ) (child : Chronicle) : Prop where
  vort : curl (child.u 0 0) = (c.film 0 (K i)).arm.vort (curl (c.u 0 (K i)))
  report : relayed i c.film child.film

/-- Individual obligations. No step estimates here. -/
structure Book (i : ℕ) (p : GeoBudget) : Prop where
  cost : Cost i p
  paid : Cinema.paid i c.film
  obs {a j} : a ≤ maxAge → j ≤ K i →
    Observation i p a j c.film (c.u a j)
  pause {a j} : a ≤ maxAge → j < K i → ¬ Positive i j →
    curl (c.u a (j + 1)) = curl (c.u a j)
  seam {a} : a < maxAge → curl (c.u (a + 1) 0) = curl (c.u a (K i))

lemma Book.roll {i a : ℕ} {p : GeoBudget} {c : Chronicle} (b : c.Book i p) (ha : a ≤ maxAge) :
    Roll i a c.film := ⟨b.paid, ha⟩

/-- Put two books side by side, fixing a normalization. -/
structure Duet where
  σ : ℝ
  c₀ : Chronicle
  c₁ : Chronicle

namespace Duet

variable (d : Duet)

def dy (a j : ℕ) := rise d.σ (d.c₀.y a j) (d.c₁.y a j)

def du (a j : ℕ) := rise d.σ (d.c₀.u a j) (d.c₁.u a j)

/-- The birth discrepancy test. -/
def Start (i : ℕ) : Prop := ∀ x, hits .secant i 0 0 x (d.dy 0 0 x)

def Settled (i : ℕ) : Prop :=
  ∀ ⦃a j⦄, a ≤ maxAge → j ≤ K i → ∀ x, hits .secant i a j x (d.dy a j x)

/-- Physical input at two histories. Other inputs for renewal include
slot-wise sensitivity, and birth prices. -/
structure Pair (i : ℕ) (p : GeoBudget) : Prop where
  fst : d.c₀.Book i p
  snd : d.c₁.Book i p
  jet {a j} : a ≤ maxAge → j ≤ K i →
    JetBoundOn (m + 3) 1 1 (d.du a j) (Lens.arena i a j) (high 951.9 i)
  step {a j} : a ≤ maxAge → Positive i j → ∀ x ∈ Lens.arena i a j,
    ‖rise d.σ (d.c₀.stepError p a j) (d.c₁.stepError p a j) x‖ ≤
      (d.c₁.film a j).duration * chilly 0.0055 i

/-- Velocity recovery output needed for measurement renewal. -/
def Recovered (i : ℕ) : Prop :=
  ∀ ⦃a j⦄, a ≤ active → Positive i j →
    VentPrice i a j (m + 1)
      (rise d.σ (d.c₀.mismatch i a j) (d.c₁.mismatch i a j))

end Duet
end Chronicle

open Chronicle

/-!
# Residual lock test (Paper V §14)

From `Start`, the two birth prices on one slot secant (bay
and protected ball), renew through all displayed years. In
particular, get back both birth prices at **half** the score at
issue into the next slot.

Besides birth prices the inputs are:

* individual properties (`Book`);
* physical velocities, crude discrepancy and step error bill
  (`Duet.Pair`);
* two-price through-film comparison (`MovieBond`).

In particular **not** needing accurate velocity recovery as input.
The conclusion `Settled` feeds into the shell test (`hits.shell`),
which velocity recovery uses — even before improving that test —
and also into control renewal.
-/

class Renewed (i : ℕ) : Prop where
  start {p} {c₀ c₁ : Chronicle} :
    c₀.Book i p → c₁.Book i p → (Duet.mk 1 c₀ c₁).Start i
  renew {p} {d : Duet} :
    d.Pair i p → MovieBond i d.σ d.c₁.film d.c₀.film →
    d.Start i → d.Settled i
  issue {p} {d : Duet} {c₀ c₁ : Chronicle} :
    d.Pair i p → MovieBond i d.σ d.c₁.film d.c₀.film →
    d.Settled i → d.c₀.Sends i c₀ → d.c₁.Sends i c₁ →
    (Duet.mk (d.σ / 2) c₀ c₁).Start i

class Renewal : Prop where
  good : Ev i, Renewed i

/-!
# Feedback measurements in the lock test (Paper V §§14–15)

First calibrate the *jump* errors at markers, without assuming
any accuracy of renewal. This is an input to the residual comparison.
Then, **after** renewal and velocity recovery, read out the control
test at half-price (across all years).
-/

class Metered (i : ℕ) : Prop where
  marked {p} {d : Duet} :
    d.Pair i p → MovieBond i d.σ d.c₁.film d.c₀.film →
    ∀ ⦃j⦄, j < K i →
    Score.Marked i j (d.dy 0 j) (d.dy 0 (j + 1))
  step {p} {d : Duet} :
    d.Pair i p → MovieBond i d.σ d.c₁.film d.c₀.film →
    d.Settled i → d.Recovered i →
    ∀ a ≤ maxAge, ∀ j,
    CtrlStep i a j (d.σ / 2) (d.c₁.film.raw a j) (d.c₀.film.raw a j)

class MeterKit : Prop where
  good : Ev i, Metered i

end OAI.MathematicalPhysics.NavierStokes.ReturningProfiles.Locking
