module

public import OAI.MathematicalPhysics.VacuumCollapse.StableAttractors.Ep.Line.Dock
public import OAI.MathematicalPhysics.VacuumCollapse.StableAttractors.Ep.ThirdPacketFlightFilm
public import OAI.MathematicalPhysics.VacuumCollapse.StableAttractors.Packet.Scope
public import OAI.MathematicalPhysics.VacuumCollapse.StableAttractors.Packet.ParcelMotion

/-!
# Equations in the packet frame

Equipment for the single packet flight: regions, profile bounds,
and equations. Target: `flow` vanishes (up to negligible error),
i.e. a matrix ODE for the normalized branch state in comoving
coordinates, plus a small packet-operator term.
-/

namespace OAI.MathematicalPhysics.VacuumCollapse.StableAttractors.Ep.Line.Flight

set_option autoImplicit false

@[expose] public section
noncomputable section

open Packet ER PS Fifth
open scoped Matrix.Norms.Elementwise

variable [Epoch]

/-! ## Regions of estimation -/

/-- Hypotheses on a single slice. -/
structure Sail (b : ℋ Birth) (t : ℋ ℝ) : Prop where
  shape : Shape b.parcel
  air : Air b t

/-- Hypotheses on the full interval. -/
structure Sea (b : ℋ Birth) (I : ℋ (Set ℝ)) : Prop where
  shape : Shape b.parcel
  thick : Thick I fastT
  air {t : ℋ ℝ} : Ev (t ∈ I) → Air b t

theorem Sea.sail {b : ℋ Birth} {I : ℋ (Set ℝ)} (hs : Sea b I)
    {t : ℋ ℝ} (ht : Ev (t ∈ I)) : Sail b t :=
  ⟨hs.shape, hs.air ht⟩

/-- Low input condition. -/
abbrev Soft (t : ℋ ℝ) (l : ℋ LF) := AxisLow t (100*p) l

def Bearing (I : ℋ (Set ℝ)) (l : ℋ LF) : Prop :=
  ∀ ⦃t : ℋ ℝ⦄, Ev (t ∈ I) → Soft t l

structure Here (b : ℋ Birth) (I : ℋ (Set ℝ)) (y : ℋ (X 4)) : Prop where
  time : Ev (y 0 ∈ I)
  box : Ev (X.tail y ∈ b.parcel.box)

/-- Phase point (aligned) used for packet operators. The spatial input is comoving. -/
def mode [Cur] (b : Birth) (t : ℝ) (x : X 3) (k : Net.Key) : Z4 :=
  (X.cons t (b.pos t x), b.freq t (Net.eta k))

/-! ## Profile conventions -/

section
open scoped Est
variable {E : Type} [NormedAddCommGroup E] [NormedSpace ℂ E]

/-- Uniform packet bounds on the interval. -/
def Roller (b : ℋ Birth) (I : ℋ (Set ℝ)) (r : ℝ) (f : ℋ (X 4 → E)) : Prop :=
  ∀ ⦃t : ℋ ℝ⦄, Ev (t ∈ I) → Roll b.parcel f t fastT (K.val ^ r)

/-- Packet class without a specified size. -/
@[estimate f]
def Rollable (b : ℋ Birth) (I : ℋ (Set ℝ)) (f : ℋ (X 4 → E)) : Prop :=
  ∃ r, Roller b I r f

end

section
variable {E : Type} [Norm E]

/-- Size on values alone in the box. On rolling profiles, we can renew derivative
bounds whenever the size improves; see `Load`. -/
def Sized (b : ℋ Birth) (I : ℋ (Set ℝ)) (r : ℝ) (f : ℋ (X 4 → E)) : Prop :=
  ∀ y : ℋ (X 4), Here b I y → K.Bd r (f y)

/-- With a depth weight. -/
def Budget (b : ℋ Birth) (I : ℋ (Set ℝ)) (w r : ℝ) (f : ℋ (X 4 → E)) : Prop :=
  ∀ y : ℋ (X 4), Here b I y →
    K.g.Dom (f y) (b.d (y 0) ^ w * K.val ^ r)

def Absent (b : ℋ Birth) (I : ℋ (Set ℝ)) (f : ℋ (X 4 → E)) : Prop :=
  ∀ y : ℋ (X 4), Here b I y → K.Negl (f y)

end

/-! ## Equations -/

abbrev BranchVec := BIndex → ℂ
abbrev State := X 4 → BranchVec

/-- Weight exponent normalizing the branch variable
(`index` in `Post`'s higher-level API, which doesn't depend publicly on this file). -/
def power : ℝ := Source.m rates - 0.5

section

/-- Multiply by a depth weight. -/
def tint (b : Birth) (w : ℝ) {E : Type} [SMul ℝ E] (f : X 4 → E) : X 4 → E :=
  fun y => b.d (y 0) ^ w • f y

/-- Infinitesimal dilation, real symbol. -/
def dial (z : Z4) : ℝ :=
  z.2 ⬝ᵥ (Birth.slope * (X.tail z.1 - Cyl.focus))

variable [Cur]

/-- Remainder of the generator after passing to comoving coordinates,
normalizing the branch variable, and subtracting the axis matrix. -/
def tailSym (l : LF) (z : Z4) : Matrix BIndex BIndex ℂ :=
  pScope.gen (glass l) 1 z + (Complex.I * (dial z : ℂ)) • 1 -
    (rates.κ * power) • 1 - cx (axisMatrix (z.1 0))

/-- Leading ODE. -/
def linear (q : State) : State :=
  fun y => (cx (axisMatrix (y 0))).mulVec (q y)

/-- The small packet-operator term in comoving coordinates. -/
def wake (b : Birth) (l : LF) (q : State) : State :=
  cpOpT b (tailSym l) q

/-- Flow equation. -/
def flow (b : Birth) (l : LF) (q : State) : State :=
  pd 0 q - linear q - wake b l q

/-- Read normalized branch data. -/
def note (b : Birth) (l : LF) (u : CLight) : State :=
  tint b (-power) (cpOpT b (pScope.read (glass l) 1) u)

/-- Reconstruct displacement. -/
def rise (b : Birth) (l : LF) (q : State) : CLight :=
  tint b power (cpOpT b (pScope.lift (glass l) 1) q)

/-- Velocity graph. -/
def velo (b : Birth) (l : LF) (u : CLight) : CLight :=
  cpOpT b (pScope.vel (glass l) 1) u

/-- Equation residual in aligned components, evaluated in comoving coordinates.
Displacement and residual include weights. -/
def residual (b : Birth) (l : LF) (u : CLight) : CLight :=
  fun y =>
    let h := u ∘ b.uncom
    let x := b.com y
    pd 0 (pd 0 h) x - ((glass l).wave x).acc h x

end

end
end

end OAI.MathematicalPhysics.VacuumCollapse.StableAttractors.Ep.Line.Flight
