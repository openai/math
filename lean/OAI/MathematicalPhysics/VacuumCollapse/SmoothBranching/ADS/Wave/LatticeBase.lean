module

public import OAI.MathematicalPhysics.VacuumCollapse.SmoothBranching.ADS.WaveEchoCanopy
public import OAI.MathematicalPhysics.VacuumCollapse.SmoothBranching.ADS.WavePackRad
public import OAI.MathematicalPhysics.VacuumCollapse.SmoothBranching.ADS.Wave.Gauze

/-!
# The station lattice: variables and frozen data

Reflecting proof; see `ADS`, chapters on station mechanics and synthesis
(`imech`, `isynth`). Here `Sh` assembles the variables, and `Loft` records
background data, including a reference state. We use additive coordinates,
not rebuilding the local chart shapes or moving the slices at each step.

Besides this vocabulary there are some parameters:

* tier milestones for the allowed bandwidths;
* scaling and finite-part constants;
* the rotation step (for averaging around the axis). We use a rational
  fraction here; the denominator is long compared with angular frequencies,
  short compared with windows for slow variation.

The final definitions in this file are contracts just for **data**:
`Loft`, `Vapor`, `Turn`.
-/

namespace OAI.MathematicalPhysics.VacuumCollapse.SmoothBranching.ADS.Wave

set_option autoImplicit false
set_option genSizeOf false
set_option genInjectivity false

@[expose] public section
noncomputable section

open ZoomCalc

/-- Reservations for satellite starts; later solves may ask for new starts
without disturbing earlier ones. -/
inductive Room
  | first
  | second
  | round
  | pay
  deriving DecidableEq

variable [Request] [Design]

/-- Sum of a base exponent one and a small excess.
The active waves of the reference state use at most this tier. -/
abbrev baseTier : ℝ := 1 + a₁ / 8

/-- Lower and upper tiers at the respective stages; there is slack. -/
def Room.lo : Room → ℝ
  | .first => 1 + a₁ / 7
  | .second => 1 + a₁ / 4
  | .round => 1 + 2 * a₁ / 5
  | .pay => 1 + 3 * a₁ / 5

def Room.hi : Room → ℝ
  | .first => 1 + a₁ / 5
  | .second => 1 + a₁ / 3
  | .round => 1 + a₁ / 2
  | .pay => 1 + 3 * a₁ / 4

variable [Block]

/-- Scaling of the gas force coordinate. -/
abbrev gasSize : K := mon (Ar / 2)

/-- Primary scale ratio. -/
abbrev primaryβ : K := mon (Bb - Vv)

/-- Constant. -/
def const0 : K := K.real (2 * Real.log 2 - 1 / 2)

def turnSeed : K := K.floor (mon (-Jj / 200))

def turnPeriod : K := 4 * turnSeed + 1

def turnStep : K := 2 * K.pi * turnSeed / turnPeriod

/-! ## State vector -/

variable [Loom]

/-- Station variables in split coordinates. As in `ADS`, divide out
satellite amplitude powers; this makes zero occupation a regular point
of the maps needed in the inverse argument. -/
@[ext (iff := false)] structure Sh where
  /-- Waves in cell units, in divided rows. -/
  X : Site → Word → Rad
  /-- Occupation variable. -/
  lam : Site → K
  /-- Phase detuning in cell units. -/
  nu : Site → Word
  /-- Common angular field at time zero. -/
  W : KS2 → K
  /-- Gas force at ordinary sites, in units of `gasSize`. -/
  f : Site → K
  /-- Common scalar level. -/
  D : K
  /-- Column coefficients: time, tilt (one transverse direction), phase. -/
  t : Site → K
  k : Site → K
  ph : Site → Word

namespace Sh

def tuple : Sh ≃ (Site → Word → Rad) × (Site → K) × (Site → Word) × (KS2 → K) × (Site → K) × K ×
    (Site → K) × (Site → K) × (Site → Word) where
  toFun x := (x.X, x.lam, x.nu, x.W, x.f, x.D, x.t, x.k, x.ph)
  invFun x := ⟨x.1, x.2.1, x.2.2.1, x.2.2.2.1, x.2.2.2.2.1, x.2.2.2.2.2.1, x.2.2.2.2.2.2.1,
    x.2.2.2.2.2.2.2.1, x.2.2.2.2.2.2.2.2⟩
  left_inv _ := rfl
  right_inv _ := rfl

section

-- Instance search on this product needs to construct terms larger than the usual limit.

set_option synthInstance.maxSize 4096

-- Spell out operations to make reduction at projections cheaper.

instance : AddCommGroup Sh :=
  { tuple.addCommGroup with
    zero := ⟨0, 0, 0, 0, 0, 0, 0, 0, 0⟩
    add x y := ⟨x.X + y.X, x.lam + y.lam, x.nu + y.nu, x.W + y.W, x.f + y.f, x.D + y.D, x.t + y.t,
      x.k + y.k, x.ph + y.ph⟩
    sub x y := ⟨x.X - y.X, x.lam - y.lam, x.nu - y.nu, x.W - y.W, x.f - y.f, x.D - y.D, x.t - y.t,
      x.k - y.k, x.ph - y.ph⟩
    neg x := ⟨-x.X, -x.lam, -x.nu, -x.W, -x.f, -x.D, -x.t, -x.k, -x.ph⟩ }

instance : Module K Sh :=
  { tuple.addEquiv.module K with
    smul t x := ⟨t • x.X, t • x.lam, t • x.nu, t • x.W, t • x.f, t • x.D, t • x.t, t • x.k,
      t • x.ph⟩ }

instance : Prices Sh := Gauze.prices tuple
instance : Arcs Sh := Gauze.arcs tuple
instance : Gauze Sh := Gauze.equiv tuple

end

theorem price_iff {p} {x : Sh} : Price p x ↔
    Price p x.X ∧ Price p x.lam ∧ Price p x.nu ∧ Price p x.W ∧ Price p x.f ∧ Price p x.D ∧
    Price p x.t ∧ Price p x.k ∧ Price p x.ph := Iff.rfl

theorem arc_iff {x : K → Sh} : Arc x ↔
    Arc (fun s => (x s).X) ∧ Arc (fun s => (x s).lam) ∧ Arc (fun s => (x s).nu) ∧
    Arc (fun s => (x s).W) ∧ Arc (fun s => (x s).f) ∧ Arc (fun s => (x s).D) ∧
    Arc (fun s => (x s).t) ∧ Arc (fun s => (x s).k) ∧ Arc (fun s => (x s).ph) := Iff.rfl

variable (x y : Sh) (a : K)

@[simp] theorem zero_X : (0 : Sh).X = 0 := rfl
@[simp] theorem add_X : (x + y).X = x.X + y.X := rfl
@[simp] theorem sub_X : (x - y).X = x.X - y.X := rfl
@[simp] theorem neg_X : (-x).X = -x.X := rfl
@[simp] theorem smul_X : (a • x).X = a • x.X := rfl

def eye_X : Eye Sh (Site → Word → Rad) :=
  ⟨X, add_X, fun _ _ => rfl, fun h => h.1, fun h => h.1⟩

@[simp] theorem zero_lam : (0 : Sh).lam = 0 := rfl
@[simp] theorem add_lam : (x + y).lam = x.lam + y.lam := rfl
@[simp] theorem sub_lam : (x - y).lam = x.lam - y.lam := rfl
@[simp] theorem neg_lam : (-x).lam = -x.lam := rfl
@[simp] theorem smul_lam : (a • x).lam = a • x.lam := rfl

def eye_lam : Eye Sh (Site → K) :=
  ⟨lam, add_lam, fun _ _ => rfl, fun h => h.2.1, fun h => h.2.1⟩

@[simp] theorem zero_nu : (0 : Sh).nu = 0 := rfl
@[simp] theorem add_nu : (x + y).nu = x.nu + y.nu := rfl
@[simp] theorem sub_nu : (x - y).nu = x.nu - y.nu := rfl
@[simp] theorem neg_nu : (-x).nu = -x.nu := rfl
@[simp] theorem smul_nu : (a • x).nu = a • x.nu := rfl

def eye_nu : Eye Sh (Site → Word) :=
  ⟨nu, add_nu, fun _ _ => rfl, fun h => h.2.2.1, fun h => h.2.2.1⟩

@[simp] theorem zero_W : (0 : Sh).W = 0 := rfl
@[simp] theorem add_W : (x + y).W = x.W + y.W := rfl
@[simp] theorem sub_W : (x - y).W = x.W - y.W := rfl
@[simp] theorem neg_W : (-x).W = -x.W := rfl
@[simp] theorem smul_W : (a • x).W = a • x.W := rfl

def eye_W : Eye Sh (KS2 → K) :=
  ⟨W, add_W, fun _ _ => rfl, fun h => h.2.2.2.1, fun h => h.2.2.2.1⟩

@[simp] theorem zero_f : (0 : Sh).f = 0 := rfl
@[simp] theorem add_f : (x + y).f = x.f + y.f := rfl
@[simp] theorem sub_f : (x - y).f = x.f - y.f := rfl
@[simp] theorem neg_f : (-x).f = -x.f := rfl
@[simp] theorem smul_f : (a • x).f = a • x.f := rfl

def eye_f : Eye Sh (Site → K) :=
  ⟨f, add_f, fun _ _ => rfl, fun h => h.2.2.2.2.1, fun h => h.2.2.2.2.1⟩

@[simp] theorem zero_D : (0 : Sh).D = 0 := rfl
@[simp] theorem add_D : (x + y).D = x.D + y.D := rfl
@[simp] theorem sub_D : (x - y).D = x.D - y.D := rfl
@[simp] theorem neg_D : (-x).D = -x.D := rfl
@[simp] theorem smul_D : (a • x).D = a • x.D := rfl

def eye_D : Eye Sh K :=
  ⟨D, add_D, fun _ _ => rfl, fun h => h.2.2.2.2.2.1, fun h => h.2.2.2.2.2.1⟩

@[simp] theorem zero_t : (0 : Sh).t = 0 := rfl
@[simp] theorem add_t : (x + y).t = x.t + y.t := rfl
@[simp] theorem sub_t : (x - y).t = x.t - y.t := rfl
@[simp] theorem neg_t : (-x).t = -x.t := rfl
@[simp] theorem smul_t : (a • x).t = a • x.t := rfl

def eye_t : Eye Sh (Site → K) :=
  ⟨t, add_t, fun _ _ => rfl, fun h => h.2.2.2.2.2.2.1, fun h => h.2.2.2.2.2.2.1⟩

@[simp] theorem zero_k : (0 : Sh).k = 0 := rfl
@[simp] theorem add_k : (x + y).k = x.k + y.k := rfl
@[simp] theorem sub_k : (x - y).k = x.k - y.k := rfl
@[simp] theorem neg_k : (-x).k = -x.k := rfl
@[simp] theorem smul_k : (a • x).k = a • x.k := rfl

def eye_k : Eye Sh (Site → K) :=
  ⟨k, add_k, fun _ _ => rfl, fun h => h.2.2.2.2.2.2.2.1, fun h => h.2.2.2.2.2.2.2.1⟩

@[simp] theorem zero_ph : (0 : Sh).ph = 0 := rfl
@[simp] theorem add_ph : (x + y).ph = x.ph + y.ph := rfl
@[simp] theorem sub_ph : (x - y).ph = x.ph - y.ph := rfl
@[simp] theorem neg_ph : (-x).ph = -x.ph := rfl
@[simp] theorem smul_ph : (a • x).ph = a • x.ph := rfl

def eye_ph : Eye Sh (Site → Word) :=
  ⟨ph, add_ph, fun _ _ => rfl, fun h => h.2.2.2.2.2.2.2.2, fun h => h.2.2.2.2.2.2.2.2⟩

end Sh

instance : Inhabited Sh := ⟨0⟩

/-! ## Data -/

/-- Reference state and background data.

`beta` gives the cell unit relative to the common gap-times-v scale; this
ratio is kept fixed in correction steps, absorbing any needed dilation
into the wave variables themselves.
`tilt` is used as a weight, including the case zero (exact axiality).
The slice is a linear constraint on the primary corrections. -/
class Loft where
  o : Sh
  tray : Tray
  beta : Site → K
  tilt : Site → K
  wind : Site → Word
  timeCol : Site → Word → Rad
  tiltCol : Site → Word → Rad
  phCol : Site → Clr → Word → Rad
  room : Site → Option Room
  slice : (Word → Rad) → Word → Prop

/-- Solution maps of the equilibrium lattice equations. Arguments are arrays:
masses first and scaled forcing second (`Sh.f`; primary entry can be ignored).
Gaps are normalized; potentials are adjusted. Only used on suitable inputs. -/
class Vapor where
  q : (Site → K) → (Site → K) → Site → K
  gap : (Site → K) → (Site → K) → Site → K
  pot : (Site → K) → (Site → K) → Site → K

/-- Pattern for tiny angular commands, including the impact target via
a scalar potential. -/
class Turn where
  cmd : KS2 → K
  imp : KS2 → K

end
end

end OAI.MathematicalPhysics.VacuumCollapse.SmoothBranching.ADS.Wave
