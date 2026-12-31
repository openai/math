module
public import OAI.MathematicalPhysics.VacuumCollapse.StableAttractors.Focus.FocusPencil
public import OAI.MathematicalPhysics.VacuumCollapse.StableAttractors.SecondFocusJob
public import OAI.MathematicalPhysics.VacuumCollapse.StableAttractors.Focus.Plot

/-!
# The regular mean variables ([V] K4)

These are series for the regular part of the slow metric (excluding
localized polar subtractions at diamonds), slots, and slow profile.
We store these in a tickwise format as no circle harmonics are needed;
a `Scroll` adds phase and wave.
-/

@[expose] public section
noncomputable section

namespace OAI.MathematicalPhysics.VacuumCollapse.StableAttractors.Focus

set_option autoImplicit false

open ER
open Source (Config Slots Profile)

/-- Regular series type. -/
abbrev Book (E : Type) := Tick → E

namespace Book
variable {E : Type}

/-- Internal bookkeeping: finitely supported, even orders only. -/
def OK [Zero E] (b : Book E) : Prop :=
  (Function.support b).Finite ∧ ∀ t, Odd t.n → b t = 0

/-- Monomial sum in frequency to minus a quarter and variation parameter.
Used with finite support; only up to first power in the second parameter. -/
def eval [AddCommMonoid E] [SMul ℝ E] (z : ℝ × ℝ) (b : Book E) : E :=
  ∑ᶠ t, t.mono z • b t

end Book

/-- Series of chords: metric, slots, slow profile. "Regular" here
doesn't exclude a cusp. See `Trench`. -/
structure Logbook (c : Config) where
  /-- Regular metric, pulled-back tensor. -/
  metric : Book TenF
  slots : Book (ℝ → Slots c)
  profile : Book Profile

structure Logbook.OK {c : Config} (b : Logbook c) : Prop where
  metric : b.metric.OK
  slots : b.slots.OK
  profile : b.profile.OK

/-- The main exterior quantities: logbook with phase and wave amplitude. -/
structure Scroll (c : Config) extends Logbook c where
  phase : Book ScalF
  amp : Ten Sheet

/-- Finite support, reality, harmonic conditions. The amplitude enters as
`G + a⁴ * amp`; `mean` here says it's normalized to mean zero. -/
structure Scroll.OK {c : Config} (b : Scroll c) : Prop extends b.toLogbook.OK where
  phase : b.phase.OK
  finite : ∀ i, Rows.Finite (b.amp i)
  reality : ∀ i, Rows.Reality (b.amp i)
  mean : ∀ i t, t.k = 0 → Rows.coef t (b.amp i) = 0

variable {c : Config}

/-- Encode real no-harmonic coefficients as a sheet. -/
def Book.sheet (v : Book ScalF) : Sheet :=
  ⟨fun i => if i.k = 0 then fun x => (v i.tick x : ℂ) else 0⟩

/-- Metric sheets. -/
def Logbook.G (b : Logbook c) : Ten Sheet :=
  fun i => Book.sheet (fun t x => b.metric t x i)

/-- Ports as real series. -/
abbrev Codes := Book (Veil.Pt → Ports ℝ)

def Codes.P (b : Codes) : Ports Sheet :=
  fun i => Book.sheet (fun t x => b t x i)

/-- Unit-scale exterior pencil. -/
def Scroll.pen (b : Scroll c) (u : Codes) : Pencil Sheet :=
  outer u.P b.toLogbook.G b.phase.sheet b.amp

end OAI.MathematicalPhysics.VacuumCollapse.StableAttractors.Focus
