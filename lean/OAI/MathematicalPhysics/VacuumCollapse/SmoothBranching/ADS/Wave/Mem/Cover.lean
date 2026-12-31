module

public import OAI.MathematicalPhysics.VacuumCollapse.SmoothBranching.ADS.Wave.MemChart

/-!
# Chart geometry and calculus

Reflecting proof (ADS hcell).
Contracts for passing from profile variables to packets and cell equations,
independent of the solution method in profile variables.
"Sharp" here refers to the tube widths. We are mostly concerned
with qualitative statements, liftability, and coarse price estimates.

* `Seat.Stop`: small-amplitude, width-controlled displacements. They
  have a geometry `Seat.View` including an updated canopy with
  frequencies read off from the chart (kept fixed for the primary).
  It gives the right tube conditions (`Seat.Window`).
* `Seat.Frame` packages this geometry, the resulting tube conditions
  and some calculations here, including mass estimates.
* `Seat.Opening`: as we visit smaller neighborhoods, or when no
  primary tubes are used, these widths can be chosen sharp.
* `Seat.Turns`: covariance in these coordinates.
* `CoverTheory`: geometry, width, and analytic properties.
-/

namespace OAI.MathematicalPhysics.VacuumCollapse.SmoothBranching.ADS.Wave.Mem

set_option autoImplicit false
set_option genSizeOf false
set_option genInjectivity false

@[expose] public section
noncomputable section

open ZoomCalc

variable [Request] [Design] [Block] [Loom]

open Pack
open scoped Matrix

/-! ## Venue -/

namespace Venue

def reset (v : Venue) (q : ℝ) : Venue := { v with p := q }

structure Room (v : Venue) : Prop where
  cash : IsWallet fun t x => v.Fit x ∧ Price t x
  finite {x} : v.Fit x → ∃ t, Price t x
  mono {x q} : v.Fit x → v.p ≤ q → (v.reset q).Fit x

end Venue

/-! ## Visit conditions -/

namespace Seat

variable (s : Seat)

/-- Assumptions for a chart displacement. -/
structure Stop (primary : Bool) (r sat p : ℝ) (z : Vars) : Prop
    extends Sound s primary r sat where
  aperture : r ≤ p
  top : p ≤ auxTop
  visit : (s.venue r sat p).Visit z

def Permit (sat p : ℝ) (lam : K) : Prop :=
  High 0 lam ∧ (lam ≠ 0 → s.Active 0 ∧ sat ≤ p)

/-- Width to use when testing packets etc. For ordinary cells it's free;
for the primary a slightly stronger smallness condition on the frequencies
may be needed. Use with `Stop`. -/
structure Opening (primary : Bool) (r sat p : ℝ) (z : Vars) (q : ℝ) : Prop where
  ge : p ≤ q
  le : q ≤ 1.1
  wide : q = 1.1 ∨ (s.venue r sat p).Normal primary z

/-! ## Geometry at the actual variables x -/

def roof (primary : Bool) (x : Vars) : Canopy :=
  (s.form primary 0 x).can

section

variable (primary : Bool) (r sat p : ℝ) (x : Vars)

local notation "v" => s.venue r sat p
local notation "C" => s.roof primary x

/-- Geometry and bounds at actual profile variables. -/
structure View : Prop where
  shape : (v).Shape x
  mass {i} : s.Active i → ∀ j ψ, 0 < x.m i j ψ ∧ ExactPrice 0 (x.m i j ψ)
  freq {i} : s.Active i → ∀ j ψ,
    0 < x.f i j ψ ∧ ExactPrice (2*r-2*(v).ec i) (x.f i j ψ)
  unit {i} : s.Active i → ∀ j ψ, kip2 (x.u i j ψ) (x.u i j ψ) = 1
  u_price : Price 0 x.u
  tint {i} : s.Active i → ∀ j, Ribbon ((v).pc i) (s.tint x i j)
  hue {i} : s.Active i → ∀ j ψ, (s.tint x i j ψ).abs = 1
  wind (i j) : integralZ circleZ (s.g x i j) / s.ell^2 = s.wind s.base i
  amp (i j) : CutWeb ((v).pc i) r ((v).ec i) (s.amp x i j)
  price_amp (i) : Price 0 (s.amp x i)
  ampH (w j) : CutWeb ((v).pw w) r ((v).ew w) (s.ampH x w j)
  price_ampH (w) {t} : Price t (x.harm w) → Price t (s.ampH x w)

  deck : DeckOK C primary r
  fits (q) : (C).Fits q ↔ r ≤ q ∧ (s.Active 0 → sat ≤ q)
  positive (w) : (C).Positive w ↔ s.board.Positive w
  freqH {w} : s.board.Positive w → ∀ ψ,
    0 < (s.bowlH x w).f ψ ∧ ExactPrice (2*r-2*(v).ew w) ((s.bowlH x w).f ψ)
  windH {w} : s.board.Positive w → s.board.Pure w → ∀ j,
    integralZ circleZ (s.gH x w j) / s.ell^2 = s.wind s.base ⬝ᵥ w

  waves_car (i) : s.waves x (Stem.car i) = s.pack x i
  waves_harm {w} : Harm w → s.waves x w = s.packH x w
  pure {w} : s.waves x w ≠ 0 → s.board.Pure w
  mass_pack {i} : s.Active i →
    0 < waveMass (s.pack x i) ∧ ExactPrice 0 (waveMass (s.pack x i))
  mass_approx (i) : Price 0.95 (waveMass (s.pack x i) - x.energy i)

/-- Packet facts at an available width. -/
structure Window (q : ℝ) : Prop where
  tuned {i} : s.Active i →
    TunedPair ((C).row false (Stem.car i)) (((v).reset q).pc i) r ((v).ec i)
      s.ell (s.line i) (s.g x i)
  tunedH {w} : s.board.Positive w → s.board.Pure w →
    TunedPair ((C).row false w) (((v).reset q).pw w) r ((v).ew w)
      s.ell (s.lineH w) (s.gH x w)
  waves : Sheaf.Fits C false q (s.waves x)
  tube {P ext} : ext ≤ primary → Sheaf.Fits C ext q P →
    ∀ {w}, s.board.Pure w → Tube (((v).reset q).pw w) ((C).row false w) (P w)
  rows {P ext} : ext ≤ primary → Sheaf.Fits C ext q P →
    ((v).reset q).Fit (s.rows x P)

end

/-! ## Cell equations -/

section

variable [Through] (primary : Bool) (r sat p : ℝ) (z : Vars) (lam : K)

local notation "x" => s.atZ z
local notation "C" => s.roof primary (s.atZ z)

/-- Results at a fixed visit. -/
structure Frame : Prop where
  view : s.View primary r sat p x
  mass : 0 < (s.bud lam x).σ ∧ ExactPrice 0 (s.bud lam x).σ
  window {q} : s.Opening primary r sat p z q → s.Window primary r sat p x q
  bud {q} : s.Opening primary r sat p z q → (s.bud lam x).Fits C false q
  raw {q} : s.Opening primary r sat p z q → Sheaf.Fits C false q (s.raw lam x)
  eqn {q} : s.Opening primary r sat p z q →
    ∀ lock, (s.venue r sat q).Fit (s.eqn lock lam z)
  price (lock) :
    Price (-(c 27 : ℝ)) (s.form primary lam x, s.knobs x, s.eqn lock lam z)

/-- True occupation derivative. -/
def fuel (lock : Bool) (z : Vars) : Vars :=
  difZ (fun l => s.eqn lock l z) 0 1

local notation "v" => s.venue r sat p

/-- Derivatives at visits with sharp widths. -/
structure Slopes (lock : Bool) : Prop where
  fits {a} : (v).Fit a → (v).Fit (s.trueJac lock 0 z a)
  add {a b} : (v).Fit a → (v).Fit b →
    s.trueJac lock 0 z (a + b) = s.trueJac lock 0 z a + s.trueJac lock 0 z b
  smul {a} : (v).Fit a → ∀ t : K,
    s.trueJac lock 0 z (t • a) = t • s.trueJac lock 0 z a
  price {a t} : (v).Fit a → Price t a → Price (t - c 27) (s.trueJac lock 0 z a)
  fuel : s.Active 0 → sat ≤ p → (v).Fit (s.fuel lock z)

end

end Seat

/-! ## Axial covariance -/

def GeoVec.turn (θ : K) (a : GeoVec) : GeoVec :=
  fun i => arr4 (a i 0) (a i 1)
    (K.cos θ * a i 2 - K.sin θ * a i 3)
    (K.sin θ * a i 2 + K.cos θ * a i 3)

/-- Axial rotation in chart coordinates. -/
def Vars.turn (θ : K) (z : Vars) : Vars :=
  { z with
    m := fun i j ψ => z.m i j (ψ-θ)
    f := fun i j ψ => z.f i j (ψ-θ)
    u := fun i j ψ => z.u i j (ψ-θ)
    geo := GeoVec.turn θ z.geo
    harm := fun w j ψ => z.harm w j (ψ-θ) }

namespace Seat

variable (s : Seat)

/-- Also allow frame and phase rotations. -/
def next (θ : K) (M : KS3) (χ : Word) : Seat :=
  { s with
    frm := M
    χ := χ
    w := (KS3.az θ).rotate *ᵥ s.w
    W := s.W ∘ KS2.rotate (KS3.az θ)⁻¹
    base := s.base.turn θ }

structure Rest : Prop where
  w : s.w 0 = 0 ∧ s.w 1 = 0
  W : KS2.Axial s.W
  base : s.base.Rest

variable [Through] (primary : Bool) (r sat p : ℝ) (z : Vars) (lam θ : K) (M : KS3) (χ : Word)

local notation "s'" => s.next θ M χ
local notation "z'" => z.turn θ

structure Turns : Prop where
  stop : (s').Stop primary r sat p z'
  actual : (s').atZ z' = (s.atZ z).turn θ
  bud : (s').bud lam ((s').atZ z') =
    (s.bud lam (s.atZ z)).act (M * KS3.az θ * s.frm⁻¹) (χ - s.χ + θ • s.wind s.base)
  knobs : (s').knobs ((s').atZ z') = GeoVec.turn θ (s.knobs (s.atZ z))
  eqn (lock) : (s').eqn lock lam z' = (s.eqn lock lam z).turn θ

/-- Geometry variables whose motion is kept tiny
when asserting arc properties of the packets. -/
def motion (z : Vars) :=
  (s.ell, s.frm.1, s.τ, s.β, s.χ, s.base.f, z.f)

end Seat

/-! ## Contract -/

variable [Through]

class CoverTheory : Prop where
  room (v : Venue) : v.Room
  joint_limit {P R : Type} [Reps P R] {U : Set P} {a : P → Vars} :
    (∀ q, ∃ b, Vars.Joint b U ∧ (∀ y ∈ U, Price q (a y - b y))) →
    Vars.Joint a U
  /-- The fit space depends essentially only on the signs,
  flags, and windings. -/
  same {s s' : Seat} {primary r sat} :
    s.Sound primary r sat → s'.Sound primary r sat →
    s.sign = s'.sign → s.flag = s'.flag → s.wind s.base = s'.wind s'.base →
    ∀ p, (s.venue r sat p).Fit = (s'.venue r sat p).Fit

  frame {s : Seat} {primary r sat p z lam} :
    s.Stop primary r sat p z → s.Permit sat p lam → s.Frame primary r sat p z lam
  slopes {s : Seat} {primary r sat p z} :
    s.Stop primary r sat p z → (s.venue r sat p).Normal primary z →
    ∀ lock, s.Slopes r sat p z lock

  /-- Visits persist in tiny neighborhoods. -/
  near {s : Seat} {primary r sat p z a} :
    s.Stop primary r sat p z → (s.venue r sat p).Fit a → Price 100 a →
    s.Stop primary r sat p (z+a) ∧
    ((s.venue r sat p).Normal primary z → (s.venue r sat p).Normal primary (z+a))

  turns {s : Seat} {primary r sat p z lam} :
    s.Stop primary r sat p z → s.Permit sat p lam →
    ∀ θ M χ, s.Turns primary r sat p z lam θ M χ
  rest {s : Seat} {r sat p z} :
    s.Stop true r sat p z → s.Rest → z.Rest → ∀ lock, (s.eqn lock 0 z).Rest

  arc {s : K → Seat} {primary r sat p} {z lam} :
    (∀ t ∈ delta, (s t).Stop primary r sat p (z t) ∧ (s t).Permit sat p (lam t)) →
    Arc s → Arc z → Arc lam →
    (∀ i, Arc (fun t => |(s t).β i|)) →
    (∀ t ∈ delta, Price 300 ((s t).motion (z t) - (s 0).motion (z 0))) →
    Arc (fun t => (s t).form primary (lam t) ((s t).atZ (z t))) ∧
    Arc (fun t => (s t).knobs ((s t).atZ (z t))) ∧
    ∀ lock, Arc (fun t => (s t).eqn lock (lam t) (z t))

  joint {P R : Type} [Reps P R] {U : Set P} {s : P → Seat} {primary z lam} :
    (∀ t ∈ U, ∃ r sat p, (s t).Stop primary r sat p (z t) ∧ (s t).Permit sat p (lam t)) →
    Seat.Joint s U → Vars.Joint z U → LiftsOn lam U →
    Vars.Joint (fun t => (s t).atZ (z t)) U ∧
    Stem.Joint (fun t => (s t).form primary (lam t) ((s t).atZ (z t))) U ∧
    LiftsOn (fun t => (s t).knobs ((s t).atZ (z t))) U ∧
    ∀ lock, Vars.Joint (fun t => (s t).eqn lock (lam t) (z t)) U
  jac_joint {P R : Type} [Reps P R] {U : Set P} {s : P → Seat} {primary z a q} :
    (∀ t ∈ U, ∃ r sat p,
      (s t).Stop primary r sat p (z t) ∧ ((s t).venue r sat p).Fit (a t)) →
    Seat.Joint s U → Vars.Joint z U → Vars.Joint a U → (∀ t ∈ U, Price q (a t)) →
    ∀ lock, Vars.Joint (fun t => (s t).trueJac lock 0 (z t) (a t)) U

end
end

end OAI.MathematicalPhysics.VacuumCollapse.SmoothBranching.ADS.Wave.Mem
