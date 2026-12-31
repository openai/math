module

public import OAI.MathematicalPhysics.VacuumCollapse.SmoothBranching.ADS.Ext.G.Core

/-!
# Low-order geometry and working pencils, in the AdS iteration

* `Ticks.Tiny`, `Poised`, `Fair`: absolute bounds. The pencils are
  nearly radial in the sense spelled out here (over pulse windows).
  We use compactified area-coordinate Schwarzschild with a cylindrical
  angular factor to specify the comparison geometry.
* `Fleet`: a family of pencils to run a stage, including the tilts
  of pulse walls used for optical control. A tilt has three components
  in {-1,0,1}. (Different from tilting the three waves within a triad.)
-/

namespace OAI.MathematicalPhysics.VacuumCollapse.SmoothBranching.ADS.Ext.G

set_option autoImplicit false
set_option genSizeOf false
set_option genInjectivity false

@[expose] public section
noncomputable section

open ZoomCalc AxK

variable [Zoom]

def legSign (s : Bool) : K :=
  bif s then 1 else -1

/-- Tangential variation of the ruling, at fixed radius, with the
radius factor *stripped*. Its argument should be perpendicular to `sdir ξ`. -/
def Pencil.angular (p : Pencil K) (s : Bool) (ξ : KV 4) (v : KV 3) : KV 4 :=
  difZ (p.P s) ξ (ktx 0 v)

/-- Componentwise absolute bound. -/
def AbsV (c : K) {n : ℕ} (v : KV n) : Prop :=
  ∀ i, |v i| ≤ c

def AbsM (c : K) {m n : ℕ} (a : KMat m n) : Prop :=
  ∀ i j, |a i j| ≤ c

/-- Unit directions in an annulus. -/
def probe (x : KV 4) (i : Fin 4) : KV 4 :=
  Pi.single i (bif i == 0 then 1 else srad x)

def AnnBound (C : K) (l : ℕ) (f : KV 4 → Sq 4 K) (x : KV 4) : Prop :=
  ∀ n ≤ l, ∀ v : Fin n → Fin 4, AbsM C (iterZ n f x (probe x ∘ v))

namespace Ticks
variable (b : Ticks K)

structure Tiny : Prop where
  mass : |b.mass - 1| ≤ b.slack ^ 10
  pitch : b.pitch ≤ b.slack ^ 10
  scale : b.scale ≤ b.slack ^ 10
  m : b.m ≤ b.pitch * b.slack ^ 10
  gap : b.gap ≤ b.scale * b.slack ^ 10
  halo : b.halo ≤ b.slack ^ 10
  yaw : |b.yaw| ≤ b.slack ^ 10
  spin : |b.spin| ≤ b.slack ^ 10
  lam : |b.lam - 1| ≤ b.slack ^ 10
  rate : |b.rate - 1| ≤ b.slack ^ 10

def lapse (x : KV 4) : K :=
  1 - 2 * b.m / srad x

def sch (x : KV 4) : Sq 4 K :=
  let tt := KerrK.square dt
  let rr := KerrK.square (dr x)
  (-b.lapse x) • tt + (b.lapse x)⁻¹ • rr +
    (K.sin (srad x) / srad x)^2 • (1 - tt - rr)

def turn (ξ : KV 4) (v : KV 3) : KV 4 :=
  rot (b.yaw * ξ 0 / b.lam) (ktx 0 v)

end Ticks

/-- Low-order metric bounds, on the aperture through two derivatives.
Also absolute control of T. -/
structure Poised (b : Booth K) (g : KV 4 → Sq 4 K) (e tol : K) : Prop where
  ann : ∀ x ∈ b.Dom e, AnnBound tol 2 (g - b.sch) x
  T : ∀ x ∈ b.Dom e, AbsV tol (b.T x - dt)

/-- Smallness for nondegeneracy/transversality in the photon equation. -/
structure Prism (b : Booth K) (A : TS K → K) (e tol : K) : Prop where
  boost : ∀ y : K, |y| ≤ 2 → |b.boost y| ≤ tol
  time : ∀ z ∈ b.Band e, |(gradTS A z).1| ≤ tol
  space : ∀ z ∈ b.Band e, AbsV tol (gradTS A z).2.1
  mom : ∀ z ∈ b.Band e, AbsV tol (gradTS A z).2.2

/-- Low-order pencil geometry. The condition on `q` is very loose,
not e.g. identifying pulse membership. -/
structure Fair (b : Booth K) (p : Pencil K) (e tol : K) : Prop where
  q (s : Bool) : ∀ x ∈ b.Dom e,
    |p.q s x - (x 0 - legSign s * (srad x - K.pi/2))| ≤ tol
  dq (s : Bool) : ∀ x ∈ b.Dom e, b.Close e (p.q s x) →
    AbsV tol (p.dq s x - (dt - (legSign s / b.lapse x) • dr x))
  radial (s : Bool) : ∀ ξ ∈ b.Dom e, b.Close e (ξ 0) →
    AbsV tol (dr (p.P s ξ) - b.turn ξ (sdir ξ))
  angular (s : Bool) : ∀ ξ ∈ b.Dom e, b.Close e (ξ 0) →
    ∀ v, v ⬝ᵥ sdir ξ = 0 → AbsV 1 v →
    AbsV tol (p.angular s ξ v - b.turn ξ v)

/-! ## Working pencils -/

abbrev Tilt := Fin 3 → Option Bool

def Tilt.flat : Tilt := fun _ => none

def Tilt.ell (t : Tilt) : KV 3 := fun i =>
  match t i with
  | some s => legSign s
  | none   => 0

def Tilt.snap (ell : KV 3) : Tilt := fun i =>
  if ell i = 1 then some true else if ell i = -1 then some false else none

def Tilt.amount (t : Tilt) (y : KV 3) : K :=
  mon 2 * (t.ell ⬝ᵥ y)

/-- New wall `q`. Used over a stage (`Zoom.big` is F, tilt size F^(-2)).
Not a global storage prescription. -/
def Booth.leaning (b : Booth K) (t : Tilt) : Booth K :=
  { b with wall := fun x => b.wall x + t.amount (b.yWall x) }

namespace Pencil

def send (p : Pencil K) (x : KV 4) : Bool → KV 4 :=
  fun s => p.P s x - x

def recv (p : Pencil K) (x : KV 4) : Bool → KV 4 :=
  fun s => p.Q s x - x

structure Near (p q : Pencil K) (d : ℝ) : Prop where
  P (s : Bool) (x : KV 4) : Price d (p.P s x - q.P s x)
  Q (s : Bool) (x : KV 4) : Price d (p.Q s x - q.Q s x)

end Pencil

structure Fleet (α : Type) where
  pen : Tilt → Pencil α
  /-- Compact time to center optical control at. -/
  speaker : α

namespace Fleet

def base {α : Type} (f : Fleet α) : Pencil α := f.pen .flat

/-- The pencils of a stage, at aperture e and rate r.
With other geometry hypotheses (ticks, poised metric, regularity):
the pencils are exact, and the variation and common speaker will
allow optical control on a whole time-band by decomposing a tensor
modulo trace into multiples of the 27 null squares. -/
structure OK (b : Booth K) (g : KV 4 → Sq 4 K) (f : Fleet K) (e : K) (r : ℝ) : Prop where
  send (t : Tilt) : Stored 0 r b.spacePer (f.pen t).send
  recv (t : Tilt) : Stored 0 r b.spacePer (f.pen t).recv
  calm_send (t : Tilt) : Calm (f.pen t).send
  calm_recv (t : Tilt) : Calm (f.pen t).recv
  fair (t : Tilt) : Fair b (f.pen t) e (b.slack ^ 6)
  score (t : Tilt) : ScoreP (b.leaning t) g (f.pen t) e (· = 0) (· = 0)
  near (t : Tilt) : (f.pen t).Near f.base 1.8
  variation (t : Tilt) (s : Bool) : ∀ x ∈ b.Dom e, b.Close e (f.base.q s x) →
    Price 3.5 ((f.pen t).q s x - f.base.q s x - t.amount (f.base.y s x))
  band (t : Tilt) : ∀ x ∈ b.Dom e, srad x ≤ 6 * b.m → |x 0 / b.m - f.speaker| ≤ 10000 →
    |(f.pen t).q true x - b.start| ≤ 0.01 * b.pitch

end Fleet

/-- Common ground through a stage: controlled low geometry and
a working fleet at appropriate rates. -/
structure Ground (b : Booth K) (g : KV 4 → Sq 4 K) (f : Fleet K) (e : K) : Prop where
  ticks : b.Good
  tiny : b.Tiny
  frugal : b.Frugal 0
  slack : b.slack ≤ (1/10)^1000
  symm (x : KV 4) : (g x).IsSymm
  stored : Stored 0 (σG/100) b.spacePer g
  T : Stored 0 (σG/100) b.spacePer b.T
  poised : Poised b g e (b.slack ^ 6)
  fleet : Fleet.OK b g f e (σG/2)
  mem : e ∈ Set.Icc 0 1

end
end

end OAI.MathematicalPhysics.VacuumCollapse.SmoothBranching.ADS.Ext.G
