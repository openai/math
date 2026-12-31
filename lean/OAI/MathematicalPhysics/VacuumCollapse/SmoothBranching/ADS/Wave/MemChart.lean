module

public import OAI.MathematicalPhysics.VacuumCollapse.SmoothBranching.ADS.Wave.MemKT
public import OAI.MathematicalPhysics.VacuumCollapse.SmoothBranching.ADS.Wave.Mem.Menu
public import OAI.MathematicalPhysics.VacuumCollapse.SmoothBranching.ADS.Wave.Mem.AFKinematics

/-!
# Profile coordinates for cell mechanics

Reflecting proof (ADS hcell).

We solve equations for pure packets by splitting the helicities and
giving **each** a chirp phase. Their *frequency* difference
(in scaled variables) will be especially small. Carrier variables
describe mass and frequency as functions of longitude, together
with normalized transverse oscillator states. Harmonic amplitudes
are kept in normal form too.

* `Vars` are variables both for unknowns and rows of equations.
* `Venue`: geometry of these variables, including transverse
  widths; `Venue.Fit`: variables of this shape.
* `Menu` is ruling geometry with external potentials. `Seat`
  includes also a base point of variables, for instance from a
  principal resonance problem. Nearby variables are charted
  using normalized states, then aligned in **physical** variables.
  This makes release of the phase coordinate straightforward.
* `Seat.form`: resulting cell in packet variables.
* `Seat.eqn`: equations, including energy and pin constraints.
  The gradient equation is transformed, in particular testing
  for carriers against variations of their individual frequencies.
-/

namespace OAI.MathematicalPhysics.VacuumCollapse.SmoothBranching.ADS.Wave

set_option autoImplicit false
set_option genSizeOf false
set_option genInjectivity false

@[expose] public section
noncomputable section

open ZoomCalc

variable [Request] [Design] [Block] [Loom]

open Pack
open scoped Matrix ComplexConjugate

namespace Canopy

def Pure (C : Canopy) (w : Word) : Prop :=
  ∀ i j, w i ≠ 0 → w j ≠ 0 → C.flag i = C.flag j

def Active (C : Canopy) (i : Clr) : Prop :=
  C.flag i ≠ 0

def Pin (C : Canopy) (i : Clr) : Prop :=
  C.Active i ∧ |C.flag i| = (i.val : K)

end Canopy

namespace Mem
open Classical

def Harm (w : Word) : Prop :=
  ∀ i, Stem.car i ≠ w

/-! ## Variables and their shape -/

/-- Profile variables. -/
@[ext (iff := false)] structure Vars where
  /-- Mass. -/
  m : Clr → Chirps
  /-- Frequency. -/
  f : Clr → Chirps
  /-- Normalized transverse state (or chart variable for this). -/
  u : Clr → Sheets
  /-- Detuning with a factor ℓ². -/
  nu : Word
  /-- Level. -/
  b : K
  /-- Rescaled pin multipliers. -/
  geo : GeoVec
  /-- Harmonic amplitude, normal form. -/
  harm : Word → Sheets

namespace Vars

def tuple : Vars ≃ (Clr → Chirps) × (Clr → Chirps) × (Clr → Sheets) × Word × K × GeoVec × (Word → Sheets) where
  toFun x := (x.m, x.f, x.u, x.nu, x.b, x.geo, x.harm)
  invFun x := ⟨x.1, x.2.1, x.2.2.1, x.2.2.2.1, x.2.2.2.2.1, x.2.2.2.2.2.1, x.2.2.2.2.2.2⟩
  left_inv _ := rfl
  right_inv _ := rfl

section

-- Instance search on a product can need terms larger than the usual limit.

set_option synthInstance.maxSize 4096

-- Spell out operations for cheaper reduction at projections.

instance : AddCommGroup Vars :=
  { tuple.addCommGroup with
    zero := ⟨0, 0, 0, 0, 0, 0, 0⟩
    add x y := ⟨x.m + y.m, x.f + y.f, x.u + y.u, x.nu + y.nu, x.b + y.b, x.geo + y.geo, x.harm + y.harm⟩
    sub x y := ⟨x.m - y.m, x.f - y.f, x.u - y.u, x.nu - y.nu, x.b - y.b, x.geo - y.geo, x.harm - y.harm⟩
    neg x := ⟨-x.m, -x.f, -x.u, -x.nu, -x.b, -x.geo, -x.harm⟩ }

instance : Module K Vars :=
  { tuple.addEquiv.module K with
    smul t x := ⟨t • x.m, t • x.f, t • x.u, t • x.nu, t • x.b, t • x.geo, t • x.harm⟩ }

instance : Prices Vars := Gauze.prices tuple
instance : Arcs Vars := Gauze.arcs tuple
instance : Gauze Vars := Gauze.equiv tuple

end

theorem price_iff {p} {x : Vars} : Price p x ↔
    Price p x.m ∧ Price p x.f ∧ Price p x.u ∧ Price p x.nu ∧ Price p x.b ∧ Price p x.geo ∧
    Price p x.harm :=
  Iff.rfl

theorem arc_iff {x : K → Vars} : Arc x ↔
    Arc (fun s => (x s).m) ∧ Arc (fun s => (x s).f) ∧ Arc (fun s => (x s).u) ∧
    Arc (fun s => (x s).nu) ∧ Arc (fun s => (x s).b) ∧ Arc (fun s => (x s).geo) ∧
    Arc (fun s => (x s).harm) :=
  Iff.rfl

variable (x y : Vars) (a : K)

@[simp] theorem zero_m : (0 : Vars).m = 0 := rfl
@[simp] theorem add_m : (x + y).m = x.m + y.m := rfl
@[simp] theorem sub_m : (x - y).m = x.m - y.m := rfl
@[simp] theorem neg_m : (-x).m = -x.m := rfl
@[simp] theorem smul_m : (a • x).m = a • x.m := rfl

def eye_m : Eye Vars (Clr → Chirps) :=
  ⟨m, add_m, fun _ _ => rfl, fun h => h.1, fun h => h.1⟩

@[simp] theorem zero_f : (0 : Vars).f = 0 := rfl
@[simp] theorem add_f : (x + y).f = x.f + y.f := rfl
@[simp] theorem sub_f : (x - y).f = x.f - y.f := rfl
@[simp] theorem neg_f : (-x).f = -x.f := rfl
@[simp] theorem smul_f : (a • x).f = a • x.f := rfl

def eye_f : Eye Vars (Clr → Chirps) :=
  ⟨f, add_f, fun _ _ => rfl, fun h => h.2.1, fun h => h.2.1⟩

@[simp] theorem zero_u : (0 : Vars).u = 0 := rfl
@[simp] theorem add_u : (x + y).u = x.u + y.u := rfl
@[simp] theorem sub_u : (x - y).u = x.u - y.u := rfl
@[simp] theorem neg_u : (-x).u = -x.u := rfl
@[simp] theorem smul_u : (a • x).u = a • x.u := rfl

def eye_u : Eye Vars (Clr → Sheets) :=
  ⟨u, add_u, fun _ _ => rfl, fun h => h.2.2.1, fun h => h.2.2.1⟩

@[simp] theorem zero_nu : (0 : Vars).nu = 0 := rfl
@[simp] theorem add_nu : (x + y).nu = x.nu + y.nu := rfl
@[simp] theorem sub_nu : (x - y).nu = x.nu - y.nu := rfl
@[simp] theorem neg_nu : (-x).nu = -x.nu := rfl
@[simp] theorem smul_nu : (a • x).nu = a • x.nu := rfl

def eye_nu : Eye Vars Word :=
  ⟨nu, add_nu, fun _ _ => rfl, fun h => h.2.2.2.1, fun h => h.2.2.2.1⟩

@[simp] theorem zero_b : (0 : Vars).b = 0 := rfl
@[simp] theorem add_b : (x + y).b = x.b + y.b := rfl
@[simp] theorem sub_b : (x - y).b = x.b - y.b := rfl
@[simp] theorem neg_b : (-x).b = -x.b := rfl
@[simp] theorem smul_b : (a • x).b = a • x.b := rfl

def eye_b : Eye Vars K :=
  ⟨b, add_b, fun _ _ => rfl, fun h => h.2.2.2.2.1, fun h => h.2.2.2.2.1⟩

@[simp] theorem zero_geo : (0 : Vars).geo = 0 := rfl
@[simp] theorem add_geo : (x + y).geo = x.geo + y.geo := rfl
@[simp] theorem sub_geo : (x - y).geo = x.geo - y.geo := rfl
@[simp] theorem neg_geo : (-x).geo = -x.geo := rfl
@[simp] theorem smul_geo : (a • x).geo = a • x.geo := rfl

def eye_geo : Eye Vars GeoVec :=
  ⟨geo, add_geo, fun _ _ => rfl, fun h => h.2.2.2.2.2.1, fun h => h.2.2.2.2.2.1⟩

@[simp] theorem zero_harm : (0 : Vars).harm = 0 := rfl
@[simp] theorem add_harm : (x + y).harm = x.harm + y.harm := rfl
@[simp] theorem sub_harm : (x - y).harm = x.harm - y.harm := rfl
@[simp] theorem neg_harm : (-x).harm = -x.harm := rfl
@[simp] theorem smul_harm : (a • x).harm = a • x.harm := rfl

def eye_harm : Eye Vars (Word → Sheets) :=
  ⟨harm, add_harm, fun _ _ => rfl, fun h => h.2.2.2.2.2.2, fun h => h.2.2.2.2.2.2⟩

instance : Inhabited Vars := ⟨0⟩

end Vars

structure Vars.Joint {X R : Type} [Reps X R] (x : X → Vars) (U : Set X) : Prop where
  m (i j) : LiftsOn (fun t : X × K => (x t.1).m i j t.2) {t | t.1 ∈ U}
  f (i j) : LiftsOn (fun t : X × K => (x t.1).f i j t.2) {t | t.1 ∈ U}
  u (i j) : LiftsOn (fun t : X × K × Y => (x t.1).u i j t.2.1 t.2.2) {t | t.1 ∈ U}
  nu : LiftsOn (fun t => (x t).nu) U
  b : LiftsOn (fun t => (x t).b) U
  geo : LiftsOn (fun t => (x t).geo) U
  harm (j) : LiftsOn (fun t : X × Word × K × Y =>
    (x t.1).harm t.2.1 j t.2.2.1 t.2.2.2) {t | t.1 ∈ U ∧ IntWord t.2.1}

/-- Constant in longitude with no harmonics and no horizontal-tilt columns. -/
structure Vars.Rest (x : Vars) : Prop where
  m (i j ψ) : x.m i j ψ = x.m i j 0
  f (i j ψ) : x.f i j ψ = x.f i j 0
  u (i j ψ) : x.u i j ψ = x.u i j 0
  geo (i) : x.geo i 2 = 0 ∧ x.geo i 3 = 0
  harm : x.harm = 0

/-- Shape parameters. Use only the flags and the positive
label set from the board. A width p, usually taken in `[r, auxTop]`, is
enlarged on satellite-charged rows if necessary. -/
structure Venue where
  board : Canopy
  sign : Word
  r : ℝ
  sat : ℝ
  p : ℝ

/-- Helicity pair of scalars. -/
structure Chirps.Reg (p : ℝ) (x : Chirps) : Prop where
  ribbon (j) : Ribbon p (x j)
  flip (j : Fin 2) (ψ) : x j.rev (ψ+K.pi) = x j ψ

/-- Paired envelopes in normal form. -/
structure Sheets.Reg (p e : ℝ) (s : K) (x : Sheets) : Prop where
  web (j) : Web p (p-e) (p-e) (x j)
  flip (j : Fin 2) (ψ y) : x j.rev (ψ+K.pi) (yflip y) = s • x j ψ y

namespace Venue

variable (v : Venue)

def pw (w : Word) : ℝ := if w 0 = 0 then v.p else max v.p v.sat
def ew (w : Word) : ℝ := if w 0 = 0 then v.r else v.sat
def pc (i : Clr) : ℝ := v.pw (Stem.car i)
def ec (i : Clr) : ℝ := v.ew (Stem.car i)

structure Shape (x : Vars) : Prop where
  m (i) : Chirps.Reg (v.pc i) (x.m i)
  f (i) : Chirps.Reg (v.pc i) (x.f i)
  u (i) : Sheets.Reg (v.pc i) (v.ec i) (v.sign i) (x.u i)
  off {i} : ¬ v.board.Active i →
    x.m i = 0 ∧ x.f i = 0 ∧ x.u i = 0 ∧ x.nu i = 0
  geo {i} : ¬ v.board.Pin i → x.geo i = 0
  shot {w} : x.harm w ≠ 0 →
    Harm w ∧ UnevenWord w ∧ v.board.Positive w ∧ v.board.Pure w
  harm (w) : Sheets.Reg (v.pw w) (v.ew w) 1 (x.harm w)
  lifts (j) : LiftsOn (fun t : Word × K × Y => x.harm t.1 j t.2.1 t.2.2) {t | IntWord t.1}

/-- Shape condition for row or tangent-variable data. -/
structure Fit (x : Vars) : Prop extends v.Shape x where
  mean (i j) : integralZ circleZ (x.f i j) = 0

end Venue

/-! ## Geometry -/

@[ext (iff := false)] structure Menu where
  ell : K
  frm : KS3
  flag : Word
  τ : Word
  /-- Signed radius. -/
  β : Word
  /-- A parity sign incorporated in the second helicity. -/
  sign : Word
  /-- Rotation vector in body frame. -/
  w : Fin 3 → K
  /-- External field in body frame. -/
  W : KS2 → K
  /-- Phase arguments to allow for independent color rotations. -/
  χ : Word

namespace Menu

variable (m : Menu)

def mark := (m.ell, m.frm, m.flag, m.τ, m.β, m.sign, m.w, m.W, m.χ)

instance : Arcs Menu := Gauze.arcs mark

structure Joint {X R : Type} [Reps X R] (f : X → Menu) (U : Set X) : Prop where
  ell : LiftsOn (fun t => (f t).ell) U
  frm : LiftsOn (fun t => (f t).frm) U
  flag : LiftsOn (fun t => (f t).flag) U
  τ : LiftsOn (fun t => (f t).τ) U
  β : LiftsOn (fun t => (f t).β) U
  sign : LiftsOn (fun t => (f t).sign) U
  w : LiftsOn (fun t => (f t).w) U
  W : LiftsOn (fun t : X × KS2 => (f t.1).W t.2) {t | t.1 ∈ U}
  χ : LiftsOn (fun t => (f t).χ) U

def Active (i : Clr) : Prop := m.flag i ≠ 0

def Pin (i : Clr) : Prop := m.Active i ∧ |m.flag i| = (i.val : K)

def can (x : Vars) : Canopy :=
  ⟨m.frm, m.flag, m.τ, fun i => |m.β i|,
    fun i ψ => (x.f i 0 ψ + x.f i 1 ψ) / 2 / m.ell^2⟩

def line (i : Clr) : Line :=
  ⟨m.frm, m.τ i, m.β i⟩

def lineH (w : Word) : Line :=
  ⟨m.frm, Canopy.avg w m.τ, Canopy.avg w m.β⟩

def phase (w : Word) : KC :=
  KC.phase (m.χ ⬝ᵥ w)

variable (x : Vars)

def bowl (i : Clr) (j : Fin 2) : Bowl :=
  ⟨m.τ i, m.β i, x.f i j⟩

def bowlH (w : Word) : Bowl :=
  ⟨(m.lineH w).τ, (m.lineH w).β, fun ψ => m.ell^2 * (m.can x).F w ψ⟩

def g (i : Clr) : Chirps :=
  fun j ψ => m.β i * x.f i j ψ

def gH (w : Word) : Chirps :=
  fun _ ψ => (m.bowlH x w).β * (m.bowlH x w).f ψ

def wind (i : Clr) : K :=
  integralZ circleZ (m.g x i 0) / m.ell^2

def naked (i : Clr) (j : Fin 2) : Pattern KC :=
  (m.bowl x i j).phys (x.u i j)

def ampH (w : Word) (j : Fin 2) : Pattern KC :=
  m.phase w • (m.bowlH x w).phys (x.harm w j)

def packH (w : Word) : Rad :=
  (m.lineH w).render m.ell (m.gH x w) (m.ampH x w)

end Menu

def Vars.energy (x : Vars) (i : Clr) : K :=
  ∑ j, integralZ circleZ (x.m i j)

/-! ## Some oscillator operations -/

def alongside (u v : Y → KC) : Y → KC :=
  kip2 u v • u

def across (u v : Y → KC) : Y → KC :=
  v - alongside u v

/-- At frequency `f` take the derivative of the physical amplitude `a`
corresponding to changing the frequency in `Bowl.phys`. Apply a phase
adjustment so that the pairing with `a` is real. -/
def freqTest (f : K) (a : Y → KC) : Y → KC :=
  -- In 2 dimensions, only the argument changes
  let b := fun y => (2*f)⁻¹ • difZ a y y
  b - (KC.I * (((kip2 a b).im / (kip2 a a).re : K) : KC)) • a

/-! ## Chart -/

@[ext (iff := false)] structure Seat extends Menu where
  base : Vars

namespace Seat

variable (s : Seat)

instance : Arcs Seat := Gauze.arcs fun t => (t.toMenu, t.base)

structure Joint {X R : Type} [Reps X R] (f : X → Seat) (U : Set X) : Prop where
  menu : Menu.Joint (fun t => (f t).toMenu) U
  base : Vars.Joint (fun t => (f t).base) U

def board := s.can s.base

def venue (r sat p : ℝ) : Venue :=
  ⟨s.board, s.sign, r, sat, p⟩

/-- Take `z` as chart coordinates relative to the base. -/
def atZ (z : Vars) : Vars :=
  { s.base + z with
    u := fun i j ψ =>
      let u := s.base.u i j ψ
      let v := across u (z.u i j ψ)
      v + K.sqrt (1 - (kip2 v v).re) • u }

/-- Parallel component, for stabilizing unused chart directions. -/
def excess (z : Vars) : Vars :=
  { (0 : Vars) with u := fun i j ψ => alongside (s.base.u i j ψ) (z.u i j ψ) }

/- Station variables evaluated at **actual** Vars x rather than chart corrections z. -/

variable (x : Vars)

/-- Phase and sign for physical amplitude alignment. -/
def tint (i : Clr) (j : Fin 2) (ψ : K) : KC :=
  let t := kip2 (s.naked x i j ψ) (s.naked s.base i j ψ)
  ((if j = 0 then 1 else s.sign i) / t.abs) • (s.phase (Stem.car i) * t)

def amp (i : Clr) (j : Fin 2) : Pattern KC :=
  fun ψ => K.sqrt (x.m i j ψ) • s.tint x i j ψ • s.naked x i j ψ

def pack (i : Clr) : Rad :=
  (s.line i).render s.ell (s.g x i) (s.amp x i)

def waves (x : Vars) : Sheaf :=
  s.packH x + ∑ i, Pi.single (Stem.car i) (s.pack x i)

def bud (lam : K) (x : Vars) : Bud where
  lam := lam
  b := x.b
  w := s.frm.rotate *ᵥ s.w
  W := s.W ∘ KS2.rotate s.frm⁻¹
  nu := (s.ell^2)⁻¹ • x.nu
  X := s.waves x

def form (primary : Bool) (lam : K) (x : Vars) : Stem :=
  ⟨s.bud lam x, if primary then s.board else s.can x⟩

def knobs : GeoVec :=
  fun i => (waveMass (s.pack x i) / s.ell) • x.geo i

/-- Gradient plus pin columns. -/
def raw [Through] (lam : K) (x : Vars) : Sheaf :=
  (s.bud lam x).G + (s.form true lam x).cols { (0 : Aux) with geo := s.knobs x }

/-! ## Row coordinates -/

def beat (A Z : Pattern KC) (ψ : K) : K :=
  -2 / s.ell^2 * saw (fun t => (kip2 (A t) (Z t)).im) ψ

def freqRow (β : K) (f : K → K) (A Z : Pattern KC) (ψ : K) : K :=
  let rate := fun t => 2 * (kip2 (freqTest (f t) (A t)) (Z t)).re
  β * s.beat A Z ψ + (rate ψ - integralZ circleZ rate)

variable (P : Sheaf)

def rawAmp (i : Clr) : Sheets :=
  s.ell^2 • (s.line i).recover s.ell (s.g x i) (P (Stem.car i))

def rawAmpH (w : Word) : Sheets :=
  s.ell^2 • (s.lineH w).recover s.ell (s.gH x w) (P w)

def rawState (i : Clr) (j : Fin 2) : Pattern KC :=
  fun ψ => (K.sqrt (x.m i j ψ) * x.f i j ψ)⁻¹ • conj (s.tint x i j ψ) •
    (s.bowl x i j).std (s.rawAmp x P i j) ψ

def rawStateH (w : Word) (j : Fin 2) : Pattern KC :=
  let a := s.bowlH x w
  fun ψ => (a.f ψ)⁻¹ • conj (s.phase w) • a.std (s.rawAmpH x P w j) ψ

/-- Packet gradient rows. -/
def rows : Vars where
  m i j ψ :=
    (kip2 (x.u i j ψ) (s.rawState x P i j ψ)).re
  f i j :=
    s.freqRow (s.β i) (x.f i j) (s.amp x i j) (s.rawAmp x P i j)
  u i j ψ :=
    across (s.base.u i j ψ) (across (x.u i j ψ) (s.rawState x P i j ψ))
  nu := 0
  b := 0
  geo := 0
  harm w :=
    if Harm w ∧ s.board.Pure w then s.rawStateH x P w else 0

end Seat
end Mem

variable [Through]

/-- Level read from virial identity. -/
def Bud.readB (x : Bud) : K :=
  (2 * afAction x.lam x.X + x.σ^2 / 2 +
    ∫ᶻ n, (x.W n - Through.val 0 x.ρ n) * x.ρ n ∂kProb2) / x.σ

namespace Mem

variable (s : Seat)

/-- Constraint rows. In unlocked mode `b` is a prescribed level. -/
def Seat.control (lock : Bool) (lam : K) (x : Vars) : Vars :=
  let a := s.form true lam x
  { (0 : Vars) with
    nu := a.ears - s.base.energy
    geo := fun i => (waveMass (s.pack x i) / s.ell) • a.pins i
    b := x.b - (if lock then (s.bud lam x).readB else s.base.b) }

/-- Equations in chart coordinates. -/
def Seat.eqn (lock : Bool) (lam : K) (z : Vars) : Vars :=
  let x := s.atZ z
  s.rows x (s.raw lam x) + s.control lock lam x + s.excess z

/-! ## Geometry assumptions -/

namespace Seat

/-- Geometry and bounds for a principal base chart.
`primary` selects the primary, where in particular one uses
constant-frequency canopy tubes at the solution. -/
structure Sound (primary : Bool) (r sat : ℝ) : Prop where
  left : 1 - a₀ ≤ r
  sat_ge : r ≤ sat
  sat_le : sat ≤ auxTop
  ell_pos : 0 < s.ell
  ell : ExactPrice r s.ell
  scales (i : Clr) (hi : s.Active i) :
    ExactPrice (-2*(s.venue r sat r).ec i) (s.board.f i 0)
  valid : s.board.Valid primary auxTop
  beta {i} : s.Active i → s.board.impact i = s.β i
  sign_sq (i) : (s.sign i)^2 = 1
  pin_one : s.Pin 1
  nosat : primary = true → s.flag 0 = 0
  central : primary = false → s.τ = 0
  price : Price 0 (s.flag, s.τ, s.β)
  field : EvenZ r s.W
  shape : (s.venue r sat r).Shape s.base
  twin (i) :
    s.base.m i 0 = s.base.m i 1 ∧
    s.base.f i 0 = s.base.f i 1 ∧
    s.base.u i 0 = s.base.u i 1
  mass {i} (hi : s.Active i) (j ψ) : 0 < s.base.m i j ψ ∧ ExactPrice 0 (s.base.m i j ψ)
  unit {i} (hi : s.Active i) (j ψ) :
    kip2 (s.base.u i j ψ) (s.base.u i j ψ) = 1
  u : Price 0 s.base.u

  rough : Price (-10) (s.base, s.W, s.w)
  wind_even (i) : IntK (s.wind s.base i / 2)
  geo : s.base.geo = 0
  harm : s.base.harm = 0

end Seat

namespace Venue

/-- A chart displacement small enough to use the phase-aligned chart.
No sharp tube statement on the primary here. -/
structure Visit (v : Venue) (z : Vars) : Prop extends Fit v z where
  small : High (10^8 * (auxTop - v.r)) z
  fsmall : Price 0.97 z.f
  flip_small (i) : Price 1.5 (z.f i 0 - z.f i 1)
  fder (i j ψ) : Price 0 (difZ (z.f i j) ψ 1)

/-- Chart displacement also giving sharp tubes. -/
structure Normal (v : Venue) (primary : Bool) (z : Vars) : Prop extends Visit v z where
  static : primary = true → Price v.r z.f

end Venue

namespace Seat

/-- Point for which the cell equations hold. -/
structure Hot (primary : Bool) (r sat : ℝ) (z : Vars) : Prop extends Sound s primary r sat where
  normal : (s.venue r sat r).Normal primary z
  eqn : s.eqn (!primary) 0 z = 0

def trueJac (lock : Bool) (lam : K) (z : Vars) : Vars → Vars :=
  difZ (s.eqn lock lam) z

/-- Inverse Jacobian at a chart displacement. -/
def answer (r sat : ℝ) (z : Vars) (lock : Bool) (b : Vars) : Vars :=
  Classical.epsilon fun a => (s.venue r sat auxTop).Fit a ∧ s.trueJac lock 0 z a = b

structure Gear (r sat p : ℝ) (z : Vars) (lock : Bool) : Prop where
  fits {b} : (s.venue r sat p).Fit b →
    (s.venue r sat p).Fit (s.answer r sat z lock b)
  trueJac_answer {b} : (s.venue r sat p).Fit b →
    s.trueJac lock 0 z (s.answer r sat z lock b) = b
  answer_trueJac {a} : (s.venue r sat p).Fit a →
    s.answer r sat z lock (s.trueJac lock 0 z a) = a
  price {b t} : (s.venue r sat p).Fit b → Price t b →
    Price (t - c 27) (s.answer r sat z lock b)

/-- Solution point with invertible cell linearizations.
The frequency canopy is kept implicit. -/
structure Dial (primary : Bool) (r sat : ℝ) (z : Vars) : Prop extends Hot s primary r sat z where
  silent : z.geo = 0
  gear {p lock} : r ≤ p → p ≤ auxTop → lock ≤ !primary →
    s.Gear r sat p z lock

end Seat

/-! ## Mixed rows

The chart represents the pure packets. When returning to the full
KT system we must account also for mixed harmonics (positive words with
both ruling signs). We specify here the inversion criterion for these. -/

namespace Stem
open Classical

variable (s : Stem)

def mixed (x : Sheaf) : Sheaf :=
  fun w => if s.can.Pure w then 0 else x w

def Mixed (x : Sheaf) : Prop :=
  ∀ w, s.can.Pure w → x w = 0

def mixOp (x : Sheaf) : Sheaf :=
  s.mixed (s.dG { (0 : Bud) with X := x })

/-- Candidate inverse in the mixed sector. -/
def halfBack (primary : Bool) (x : Sheaf) : Sheaf :=
  Classical.epsilon fun y =>
    Sheaf.Fits s.can primary auxTop y ∧ s.Mixed y ∧ s.mixOp y = x

structure Half (primary : Bool) (r : ℝ) : Prop where
  back {x ext p} : ext ≤ primary → r ≤ p → p ≤ auxTop →
    Sheaf.Fits s.can ext p x → s.Mixed x →
    Sheaf.Fits s.can ext p (s.halfBack primary x) ∧
    s.Mixed (s.halfBack primary x) ∧
    s.mixOp (s.halfBack primary x) = x
  price {x q} : Sheaf.Fits s.can primary auxTop x → s.Mixed x →
    Price q x → Price (q - c 27) (s.halfBack primary x)
  injective {x} : Sheaf.Fits s.can primary auxTop x → s.Mixed x →
    s.mixOp x = 0 → x = 0

end Stem

end Mem

end
end

end OAI.MathematicalPhysics.VacuumCollapse.SmoothBranching.ADS.Wave
