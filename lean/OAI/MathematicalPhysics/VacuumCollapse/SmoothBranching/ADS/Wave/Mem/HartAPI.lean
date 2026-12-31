module

public import OAI.MathematicalPhysics.VacuumCollapse.SmoothBranching.ADS.Wave.Mem.Hart.Point.API
public import OAI.MathematicalPhysics.VacuumCollapse.SmoothBranching.ADS.Wave.Mem.HartTrapSob
public import OAI.MathematicalPhysics.VacuumCollapse.SmoothBranching.ADS.Wave.Mem.PrincipalFog

/-!
# Transverse system for one chamber

Reflecting proof, ADS §§hmem, hcell. API solving the leading Hartree problem,
including choice of the outer species.

* `Parameters`, `Allowed`: domain for chamber data.
* `Service`: solvers.
* `Laws`: conclusions.
* `Theory`: specialized to block zoom, in particular uses the same outer species
  at all sites. The data chosen for these species are shared via `Selection`.

## Normalizations

See `Vocab`. Total mass is parameterized by the **mean**, and normalized to
**one on each ruling** in this file (i.e., the actual total on that ruling
has been factored out). Species mass here includes both helicities; helicities
with the same centered oscillator up to phase, as in our branch, can be treated
together for purposes of computing the trap.

The potential is the cost (not delay, so **positive** sign in front of the
logarithm). We call its diagonal block minus eigenvalue the diagonal. Thus,
for example, a perturbation **added to the delay** corresponds to a forcing on
the **right** in the transverse linearized equation here (also divide that forcing
by the actual mass factor on the **opposite** ruling).

We solve

* coupled (pinned) row on the active species;
* diagonal on any species (e.g., passive; also polarization variations);
* diagonal at a non-carrier harmonic in the absence of the stationarity gauge.

All coordinates intrinsic to the chamber. One may assume e.g. positive
frequencies; only use on allowed data.
-/

namespace OAI.MathematicalPhysics.VacuumCollapse.SmoothBranching.ADS.Wave.Mem

set_option autoImplicit false
set_option genSizeOf false
set_option genInjectivity false

@[expose] public section
noncomputable section

section
namespace Hart
open ZoomCalc Pack
open scoped ComplexConjugate

variable [Zoom]

/-! ## Domains -/

/-- Selection data for distant membranes. -/
structure Parameters where
  kit : Kit
  margin : K
  cap : K

/-- Eligibility of primary data. Feeding `Pairing.doublet`. -/
structure Initial (R F G : K) : Prop where
  radius : R ∈ Set.Icc slipRoot slipRoot⁻¹
  narrow : F ∈ Set.Icc slipRoot slipRoot⁻¹
  broad : G ∈ Set.Icc (slipRoot * slip ^ 2) (slipRoot⁻¹ * slip ^ 2)

/-- Tolerance for the modulation. -/
def tol : K := K.exp (-K.log K.logSize / 20)

/-- Regular coefficient. -/
structure Slow (f : K → K) : Prop where
  lifts : Lifts f
  periodic : PeriodicAngle f
  half (ψ : K) : f (ψ + K.pi) = f ψ
  lip : ∃ L, ∀ x y, |f x - f y| ≤ L * |x - y|

/-- Eligibility of frequencies at a given longitude in a distant membrane. -/
structure Kit.Tuned (k : Kit) (f : Species → K) : Prop where
  freq (i) : i ∈ active false → |f i / k.freq 1 i - 1| ≤ tol
  sat_lo : K.logSize ^ 100 ≤ f .sat
  sat_hi : f .sat ≤ mon (-1/10)

/-- Eligible distant membrane data. Mass in the satellite slot is ignored;
in particular no matter what its value the satellite does not contribute
to the potential. -/
structure Parameters.Distant (c : Parameters) (p : Pairing) : Prop where
  radius : p.R = 1
  freq (i) : Slow (p.f i)
  tuned (ψ) : c.kit.Tuned (fun i => p.f i ψ)
  mass (i) : i ∈ active false → Slow (p.m i)
  total (side) :
    ∑ i ∈ (active false).filter (·.side == side), integralZ circleZ (p.m i) = 1
  close : ∃ z, |z| ≤ c.margin ∧
    ∀ i ∈ active false, ∀ ψ, |p.m i ψ - c.kit.frac z i| ≤ tol

/-- Allowed pairing for chamber solvers. -/
def Allowed (c : Parameters) (primary : Bool) (p : Pairing) : Prop :=
  if primary then ∃ R F G, p = Pairing.doublet R F G ∧ Initial R F G
  else c.Distant p

/-- Closeness of chamber coefficients. Absolute in mass, relative in frequencies. -/
structure Pairing.Near (p q : Pairing) (primary : Bool) (δ : K) : Prop where
  radius : p.R - q.R ≲ₖ[haze] δ
  freq (i) : i ∈ present primary → ∀ ψ, p.f i ψ - q.f i ψ ≲ₖ[haze] δ * p.f i ψ
  mass (i) : i ∈ active primary → ∀ ψ, p.m i ψ - q.m i ψ ≲ₖ[haze] δ

def Pairing.shift (p : Pairing) (t : K) : Pairing where
  R := p.R
  f i ψ := p.f i (ψ+t)
  m i ψ := p.m i (ψ+t)

structure Pairing.Joint {A X : Type} [Reps A X] (p : A → Pairing)
    (s : Set A) (primary : Bool) : Prop where
  radius : LiftsOn (fun a => (p a).R) s
  freq (i) : i ∈ present primary →
    LiftsOn (fun a : A × K => (p a.1).f i a.2) (s ×ˢ Set.univ)
  mass (i) : i ∈ active primary →
    LiftsOn (fun a : A × K => (p a.1).m i a.2) (s ×ˢ Set.univ)

structure Pairing.Foggy (n : ℕ) (p : K → Pairing) : Prop where
  freq (i ψ) : Fog haze n ((p 0).f i ψ) (fun t => (p t).f i ψ)
  mass (i) : i ∈ active false → ∀ ψ, Fog haze n 1 (fun t => (p t).m i ψ)

/-! ## Transverse row -/

/-- Coordinate reflection signs in a centered orbital. -/
def Centered (i : Species) (w : Orbital) : Prop :=
  ∀ y : Y, w (arr2 (-y 0) (y 1)) = w y ∧
    w (arr2 (y 0) (-y 1)) = i.parity • w y

def perp (w v : Orbital) : Orbital :=
  v - kip2 w v • w

abbrev Pin := Fin 4 → K

/-- Transverse row regularity/reversal anywhere in the active space, not
necessarily on the complex transversal. Angular liftability suffices;
spatial wave band can be flexible. -/
structure ActiveWave (primary : Bool) (r : ℝ) (v : States) : Prop where
  lifts (i) : i ∈ active primary → Lifts (Function.uncurry (v i))
  band (i) : i ∈ active primary → ∀ ψ, PhaseBand r r (v i ψ)
  periodic (i) : i ∈ active primary → PeriodicAngle (v i)
  half (i) : i ∈ active primary → ∀ ψ y,
    v i (ψ + K.pi) y = i.parity • v i ψ (arr2 (y 0) (-y 1))

namespace Pairing

variable (p : Pairing) (primary : Bool)

def diagonal (u : States) (i : Species) (ψ : K) (v : Orbital) : Orbital :=
  p.op primary u i ψ v - p.cost primary u i ψ • v

def exchange (u v : States) (i : Species) (ψ : K) : Orbital :=
  p.potential primary v u i.side (p.width i ψ) ψ (u i ψ) +
  p.potential primary u v i.side (p.width i ψ) ψ (u i ψ)

/-- Pin multipliers. -/
def pinOp (i : Species) (ψ : K) (g : Pin) (v : Orbital) : Orbital :=
  if i = .narrow then ∑ j, g j • p.pin ψ j v else 0

/-- Pin constraint. -/
def moment (u v : States) : Pin := fun j =>
  ∫ᶻ ψ, p.m .narrow ψ * (2 * (kip2 (p.pin ψ j (u .narrow ψ)) (v .narrow ψ)).re) ∂circleZ

/-- Solving the pinned transverse row for active species, in the complex
transversal, with forcing (`y`, `a`). -/
structure Solves (u y : States) (a : Pin) (v : States) (g : Pin) : Prop where
  tangent (i) : i ∈ active primary → ∀ ψ, kip2 (u i ψ) (v i ψ) = 0
  station (i) : i ∈ active primary → ∀ ψ,
    p.diagonal primary u i ψ (v i ψ) =
      perp (u i ψ) (y i ψ - p.exchange primary u v i ψ - p.pinOp i ψ g (u i ψ))
  pin : p.moment u v = a

end Pairing

/-! ## Harmonics -/

abbrev Label := Species → K

structure Small (c : Parameters) (primary : Bool) (n : Label) : Prop where
  int (i) : IntK (n i)
  bound (i) : |n i| ≤ c.cap
  off (i) : i ∉ present primary → n i = 0

namespace Pairing

variable (p : Pairing) (primary : Bool)

/-- Frequency of a harmonic. -/
def freq (n : Label) (ψ : K) : K := ∑ i, n i * p.f i ψ

/-- Operator to be tested for nonresonance at a harmonic on the given ruling. -/
def harmonic (u : States) (b : Bool) (n : Label) (ψ : K) (v : Orbital) : Orbital :=
  p.potential primary u u b (p.R / K.sqrt (p.R * p.freq n ψ)) ψ v -
    ((∑ i, n i * p.f i ψ * p.cost primary u i ψ) / p.freq n ψ) • v

/-- Fee at a harmonic; depends on whether satellite enters. -/
def harmonicFee (n : Label) (ψ : K) : K :=
  if n .sat = 0 then 1 else p.f .sat ψ ^ 2

end Pairing

/-- Non-carrier harmonic on a single ruling. -/
structure Test (c : Parameters) (primary : Bool) (p : Pairing)
    (b : Bool) (n : Label) (ψ : K) : Prop where
  small : Small c primary n
  pos : 0 < p.freq n ψ
  side (i) : i.side ≠ b → n i = 0
  noncarrier (i) : n ≠ Pi.single i 1

/-! ## Transverse stress

Here fix the uniform distant chamber. Normalization again **one per ruling**.
In particular the stress uses column density with total mass two.
We measure latitude displacement in the units of `p.width`. -/

namespace Pairing

variable (p : Pairing)

def oddForce (u : States) : States := fun i ψ =>
  p.width i ψ • ((i.σ * K.cos ψ) • yOp 1 (u i ψ) - K.sin ψ • pOp 1 (u i ψ))

/-- Column density in the unperturbed solution. -/
def column (u : States) (s : K) : K :=
  ∑ i ∈ active false, (p.m i 0 / p.width i 0) *
    ∫ᶻ x, let z := u i 0 (arr2 x (s / p.width i 0))
          (conj z * z).re

/-- Stress from `v` (the response). -/
def stress (u v : States) : K :=
  ∑ i ∈ active false, ∫ᶻ ψ, p.m i ψ * (∫ᶻ y,
    let s := p.width i ψ * y 1
    let g₁ := ∫ᶻ t in 0..s, p.column u t
    let a := u i ψ
    let b := v i ψ
    i.σ * K.cos ψ * g₁ * (2 * (conj (a y) * b y).re) +
    K.sin ψ * p.column u s * p.width i ψ *
      (conj (a y) * pOp 1 b y + conj (b y) * pOp 1 a y).re) ∂circleZ

end Pairing

/-! ## Solvers -/

/-- Core chamber solvers. First argument is the primary flag as in `Allowed`. -/
structure Crew where
  /-- Stationary branch. -/
  branch : Bool → Pairing → States
  /-- Pinned response. -/
  trans : Bool → Pairing → States → Pin → States × Pin
  /-- Diagonal inverse (given species and longitude). -/
  solo : Bool → Pairing → Species → K → Orbital → Orbital

abbrev Dye := Bool → Pairing → Bool → Label → K → Orbital → Orbital

/-- Chamber solvers and tuning data. -/
structure Service extends Crew where
  /-- Harmonic inverse (given side, label and longitude). -/
  dye : Dye
  /-- Common slope in tuning the transverse stress. -/
  slope : K
  /-- Tuned weight pivot (given frequencies). -/
  root : (Species → K) → K
  /-- Separation parameter. -/
  size : K

def Crew.stress (s : Crew) (k : Kit) (f : Species → K) (z : K) : K :=
  let p := k.uniform f z
  let u := s.branch false p
  p.stress u (s.trans false p (p.oddForce u) 0).1

/-! ## Output properties

`Regular` for one pairing. `Laws` also quantifies over pairings and expresses
global properties. The estimate variants with `_shift` allow propagation
of angular Lipschitz constants; `Near` with shifted pairing estimates
the angular coefficient increment.
-/

def Bandwidth (r : ℝ) : Prop := 0 ≤ r ∧ r ≤ 1

/-- Cost for diagonal inverse. -/
def Pairing.fee (p : Pairing) (i : Species) (ψ : K) : K :=
  if i = .sat then p.f i ψ else 1

/-- Diagonal, an inverse on the complex transversal. -/
structure SoloOK (s : Crew) (primary : Bool) (p : Pairing) (r : ℝ) (i : Species)
    (ψ : K) (y : Orbital) : Prop where
  band : PhaseBand r r (s.solo primary p i ψ y)
  tangent : kip2 (s.branch primary p i ψ) (s.solo primary p i ψ y) = 0
  solves : p.diagonal primary (s.branch primary p) i ψ (s.solo primary p i ψ y) =
    perp (s.branch primary p i ψ) y
  unique {v} : PhaseBand r r v → kip2 (s.branch primary p i ψ) v = 0 →
    p.diagonal primary (s.branch primary p) i ψ v = perp (s.branch primary p i ψ) y →
    v = s.solo primary p i ψ y
  bound (j) : sob j (s.solo primary p i ψ y) ≲ₖ[haze] p.fee i ψ * sob j y
  bound_shift (j) {t δ y'} : p.Near (p.shift t) primary δ → PhaseBand r r y' →
    sob j (s.solo primary p i (ψ+t) y' - s.solo primary p i ψ y) ≲ₖ[haze]
      (p.fee i ψ + p.fee i (ψ+t)) ^ 2 * (sob j (y'-y) + |δ| * sob (j+2) y)

/-- Pinned transverse row. -/
structure TransOK (s : Crew) (primary : Bool) (p : Pairing) (r : ℝ)
    (y : States) (a : Pin) : Prop where
  wave : ActiveWave primary r (s.trans primary p y a).1
  solves : p.Solves primary (s.branch primary p) y a
    (s.trans primary p y a).1 (s.trans primary p y a).2
  unique {v g} : ActiveWave primary r v →
    p.Solves primary (s.branch primary p) y a v g →
    (∀ i ∈ active primary, v i = (s.trans primary p y a).1 i) ∧ g = (s.trans primary p y a).2
  bound (j) {M} : (∀ i ∈ active primary, ∀ ψ, sob j (y i ψ) ≲ₖ[haze] M) →
    (∀ k, a k ≲ₖ[haze] M) →
    (∀ i ∈ active primary, ∀ ψ, sob j ((s.trans primary p y a).1 i ψ) ≲ₖ[haze] M) ∧
      (∀ k, (s.trans primary p y a).2 k ≲ₖ[haze] M)
  bound_shift (j) {t δ M L} : p.Near (p.shift t) primary δ →
    (∀ i ∈ active primary, ∀ ψ, sob (j+2) (y i ψ) ≲ₖ[haze] M) →
    (∀ k, a k ≲ₖ[haze] M) →
    (∀ i ∈ active primary, ∀ ψ, sob j (y i (ψ+t) - y i ψ) ≲ₖ[haze] L) →
    ∀ i ∈ active primary, ∀ ψ,
      sob j ((s.trans primary p y a).1 i (ψ+t) - (s.trans primary p y a).1 i ψ)
        ≲ₖ[haze] |L| + (|δ| + |t|) * |M|

/-- Inverse at a harmonic. -/
structure DyeOK (s : Crew) (d : Dye) (primary : Bool) (p : Pairing) (r : ℝ) (b : Bool) (n : Label)
    (ψ : K) (y : Orbital) : Prop where
  band : PhaseBand r r (d primary p b n ψ y)
  solves : p.harmonic primary (s.branch primary p) b n ψ (d primary p b n ψ y) = y
  unique {v} : PhaseBand r r v → p.harmonic primary (s.branch primary p) b n ψ v = y →
    v = d primary p b n ψ y
  bound (j) : sob j (d primary p b n ψ y) ≲ₖ[haze] p.harmonicFee n ψ * sob j y

structure BranchOK (primary : Bool) (p : Pairing) (u : States) : Prop where
  station : p.Stationary primary u
  centered (i) : i ∈ present primary → ∀ ψ, Centered i (u i ψ)
  tame (i) : i ∈ present primary → ∀ ψ, SchwartzCap Ultra.Budget.base 1 (u i ψ)
  lifts (i) : i ∈ present primary → Lifts (Function.uncurry (u i))
  periodic (i) : i ∈ present primary → PeriodicAngle (u i)
  half (i) : i ∈ present primary → ∀ ψ, u i (ψ+K.pi) = u i ψ
  bound_shift {δ t} : p.Near (p.shift t) primary δ →
    ∀ i ∈ present primary, ∀ ψ, SchwartzCap haze δ (u i (ψ+t) - u i ψ)

structure Regular (s : Crew) (primary : Bool) (p : Pairing) : Prop where
  branch : BranchOK primary p (s.branch primary p)
  solo {r i ψ y} : Bandwidth r → i ∈ present primary → PhaseBand r r y →
    SoloOK s primary p r i ψ y
  trans {r y} (a) : Bandwidth r → ActiveWave primary r y →
    TransOK s primary p r y a

/-- The centered positive block of the cost Hessian,
in a uniform distant chamber. -/
def depth (i : Species) : K := if i = .narrow then slip else 1

structure Gap (p : Pairing) (u : States) (c : K) : Prop where
  diagonal {i ψ v} : i ∈ active false → Centered i v → PhaseBand 1 1 v → kip2 (u i ψ) v = 0 →
    ((if i = .broad then 0.49 else c) * depth i ^ 2 * knorm2 v ^ 2 ≤
      (kip2 v (p.diagonal false u i ψ v)).re)
  exchange {v} : ActiveWave false 1 v →
    (∀ i ∈ active false, ∀ ψ, Centered i (v i ψ) ∧ kip2 (u i ψ) (v i ψ) = 0) →
    |∑ i ∈ active false, ∫ᶻ ψ, p.m i ψ * (kip2 (v i ψ) (p.exchange false u v i ψ)).re ∂circleZ|
      ≤ K.sqrt slipRoot * ∑ i ∈ active false, ∫ᶻ ψ, p.m i ψ * depth i ^ 2 * knorm2 (v i ψ) ^ 2 ∂circleZ

structure DoubletOK (u : States) (r : K) : Prop where
  const (i) : i ∈ present true → ∀ ψ, u i ψ = u i 0
  linked : LinkedPair r (u .narrow 0) (u .broad 0)

def Outer.rank (o : Outer) : ℕ :=
  (if o.1 then 2 else 0) + if o.2 then 1 else 0

structure UniformOK (p : Pairing) (u : States) (c : K) : Prop where
  const (i ψ) : u i ψ = u i 0
  real (i y) : (u i 0 y).im = 0
  gap : Gap p u c
  broad : SchwartzCap Ultra.Budget.base slipRoot (u .broad 0 - Point.ground)

structure StressOK (c : Parameters) (s : Service) (f : Species → K) : Prop where
  size : |s.root f| ≤ c.margin / 4
  zero : s.stress c.kit f (s.root f) = 0
  secant {z z'} : |z| ≤ c.margin → |z'| ≤ c.margin → z ≠ z' →
    mu * (s.stress c.kit f z - s.stress c.kit f z') - s.slope * (z - z') ≺ₖ z - z'

/-- Liftability over pairing families -/
structure JointOK (s : Crew) (primary : Bool)
    {A X : Type} [Reps A X] (p : A → Pairing) (t : Set A) : Prop where
  branch (i) : i ∈ present primary →
    LiftsOn (fun a : A × K × Y => s.branch primary (p a.1) i a.2.1 a.2.2) (t ×ˢ Set.univ)
  solo {i} {ψ : A → K} {y : A → Orbital} :
    i ∈ present primary → LiftsOn ψ t → LiftsOn (Function.uncurry y) (t ×ˢ Set.univ) →
    (∀ a ∈ t, PhaseBand 1 1 (y a)) →
    LiftsOn (fun a : A × Y => s.solo primary (p a.1) i (ψ a.1) (y a.1) a.2) (t ×ˢ Set.univ)
  trans {y : A → States} {f : A → Pin} :
    (∀ i ∈ active primary, LiftsOn (fun a : A × K × Y => y a.1 i a.2.1 a.2.2) (t ×ˢ Set.univ)) →
    LiftsOn f t → (∀ a ∈ t, ActiveWave primary 1 (y a)) →
    (∀ i ∈ active primary,
      LiftsOn (fun a : A × K × Y => (s.trans primary (p a.1) (y a.1) (f a.1)).1 i a.2.1 a.2.2)
        (t ×ˢ Set.univ)) ∧
    LiftsOn (fun a => (s.trans primary (p a) (y a) (f a)).2) t

structure CrewLaws (c : Parameters) (s : Crew) : Prop where
  regular {primary p} : Allowed c primary p → Regular s primary p
  joint {A X : Type} [Reps A X] {p : A → Pairing} {t : Set A} {primary} :
    Pairing.Joint p t primary → (∀ a ∈ t, Allowed c primary (p a)) → JointOK s primary p t
  near {p q δ} : c.Distant p → c.Distant q → p.Near q false δ →
    ∀ i ψ, SchwartzCap haze δ (s.branch false p i ψ - s.branch false q i ψ)
  shift {p} (t) : c.Distant p →
    ∀ i ψ, s.branch false (p.shift t) i ψ = s.branch false p i (ψ+t)
  fog {n p} : Pairing.Foggy n p → (∀ t ∈ delta, c.Distant (p t)) →
    ∀ i ψ, FogCap haze n 1 (fun t => s.branch false (p t) i ψ)
  doublet {R F G} : Initial R F G →
    DoubletOK (s.branch true (.doublet R F G)) (K.sqrt (G/F))
  uniform : ∃ x : ℝ, 0 < x ∧ ∀ f, c.kit.Tuned f → ∀ z, |z| ≤ c.margin →
    let p := c.kit.uniform f z
    c.Distant p ∧ UniformOK p (s.branch false p) (K.real x)

structure DyeLaws (c : Parameters) (s : Crew) (d : Dye) : Prop where
  dye {primary p r b n ψ y} : Allowed c primary p → Bandwidth r →
    Test c primary p b n ψ → PhaseBand r r y → DyeOK s d primary p r b n ψ y
  joint_dye {A X : Type} [Reps A X] {p : A → Pairing} {t : Set A} {primary}
      {b} {n : A → Label} {ψ : A → K} {y : A → Orbital} :
    Pairing.Joint p t primary → (∀ a ∈ t, Allowed c primary (p a)) →
    LiftsOn n t → LiftsOn ψ t → LiftsOn (Function.uncurry y) (t ×ˢ Set.univ) →
    (∀ a ∈ t, Test c primary (p a) b (n a) (ψ a)) → (∀ a ∈ t, PhaseBand 1 1 (y a)) →
    LiftsOn (fun a : A × Y => d primary (p a.1) b (n a.1) (ψ a.1) (y a.1) a.2) (t ×ˢ Set.univ)

structure Laws (c : Parameters) (s : Service) : Prop
    extends CrewLaws c s.toCrew, DyeLaws c s.toCrew s.dye where
  cap : c.cap ≤ slipRoot⁻¹
  size : 10^1000 ≤ s.size
  size_std : ∃ M : ℝ, s.size = K.real M
  margin {i j : Outer} : i.rank < j.rank → s.size ^ 100 * c.kit.α i ≤ c.kit.α j
  freq {primary p n} : Allowed c primary p → Small c primary n → ∀ ψ,
    slipRoot * ∑ i, |n i * p.f i ψ| ≤ |p.freq n ψ|
  size_branch {primary p i} : Allowed c primary p → i ∈ present primary → ∀ ψ y,
    (1 + Cart.size y)^10 * Cart.size (s.branch primary p i ψ y) ≤ s.size
  slope_pos : 0 < s.slope
  slope : s.slope ≐ₖ 1
  stress {f} : c.kit.Tuned f → StressOK c s f
  root : LiftsOn s.root {f | c.kit.Tuned f}

end Hart
end

/-! ## Assembly -/

section
namespace Hart
open ZoomCalc

variable [Request] [Design] [Block] [Selection]

abbrev Selection.params : Parameters := ⟨kit, margin, cap⟩

/-- Hartree theory. -/
class Theory [Limit] where
  service : Service
  laws : Laws Selection.params service
  cap : Limit.cap = Selection.cap

namespace Theory

variable [Limit] [Theory]

abbrev branch := service.branch
abbrev trans := service.trans
abbrev solo := service.solo
abbrev dye := service.dye
abbrev root := service.root
abbrev size := service.size
abbrev slope := service.slope
abbrev stress := service.stress Selection.kit

end Theory

end Hart
end

section
namespace Hart
open ZoomCalc

/-- Simultaneous choice for all chamber solvers in a zoom. -/
structure Solution [Zoom] where
  params : Parameters
  service : Service
  laws : Laws params service
  plain : params.kit.Plain
  sep {i j} : i ≠ j → params.kit.α i - params.kit.α j ≐ₖ 1
  room : slip ≤ params.margin
  small : params.margin ≺ₖ 1
  large (x : ℝ) : K.real x < params.cap

class Core : Prop where
  exists_solution : ∀ [Zoom], Nonempty Solution

namespace Core

def solution [Core] [Zoom] : Solution := Classical.choice Core.exists_solution

variable [Core] [Request] [Design] [Block]

@[instance_reducible]
def selection : Selection where
  kit := solution.params.kit
  margin := solution.params.margin
  cap := solution.params.cap
  plain := solution.plain
  sep := solution.sep
  room := solution.room
  small := solution.small
  large := solution.large

@[instance_reducible]
def theory : @Theory _ _ _ selection (@Selection.limit _ _ _ selection) :=
  letI := selection
  letI := Selection.limit
  ⟨solution.service, solution.laws, rfl⟩

end Core

end Hart
end

scoped[OAI.MathematicalPhysics.VacuumCollapse.SmoothBranching.Assembly.Main] attribute [instance] SmoothBranching.ADS.Wave.Mem.Hart.Core.selection
  SmoothBranching.ADS.Wave.Mem.Hart.Core.theory

open ZoomCalc
variable [Zoom]

private theorem root_ok : ExpOK (slip.log / 8) ∧ ExpOK (-(slip.log / 8)) := by
  have h : 0 ≤ -slip.log := by
    simpa using (log_large slip_large 0).le
  constructor
  · exact .of_nonpos (by linarith only [h])
  · exact (ExpOK.log slip⁻¹).of_le (by rw [K.log_inv]; linarith only [h])

theorem slipRoot_pos : 0 < slipRoot :=
  (K.exp_pos_iff root_ok.1).mpr root_ok.2

theorem slipRoot_pow : slipRoot ^ 8 = slip := by
  rw [← K.exp_log (pow_pos slipRoot_pos _), K.log_pow, slipRoot,
    K.log_exp root_ok.1 slipRoot_pos]
  norm_num
  rw [show (8 : K) * (slip.log / 8) = slip.log by ring, K.exp_log slip_pos]

theorem slipRoot_large (r : ℝ) : K.real r < slipRoot⁻¹ := by
  by_contra! h
  have hh := pow_le_pow_left₀ (inv_nonneg.mpr slipRoot_pos.le) h 8
  rw [inv_pow, slipRoot_pow] at hh
  exact (slip_large (r ^ 8)).not_ge (by simpa using hh)

end
end

end OAI.MathematicalPhysics.VacuumCollapse.SmoothBranching.ADS.Wave.Mem
