module

public import OAI.MathematicalPhysics.VacuumCollapse.SmoothBranching.ADS.Wave.Mem.ToneCusp
public import OAI.MathematicalPhysics.VacuumCollapse.SmoothBranching.ADS.Wave.MemToneWhisk
public import OAI.MathematicalPhysics.VacuumCollapse.SmoothBranching.ADS.Wave.Mem.PaletteAPI
public import OAI.MathematicalPhysics.VacuumCollapse.SmoothBranching.ADS.Wave.Mem.PrincipalStages
public import OAI.MathematicalPhysics.VacuumCollapse.SmoothBranching.ADS.Wave.Mem.Release

/-!
# Perturbed ordinary cells before solving the final two equations

Reflecting proof, ADS hcell.

* `Reel.front`, `Reel.drift`: principal solution and the chart displacement
  for the true cell system (up to the column).
* `Reel.stem`: corresponding physical cell data.
* `Reel.knob`, `Reel.stress`: last rotation column coefficient and axial
  stress. We will seek zeros as the ruling energies, angular speed, species
  masses, inclination vary.
* `Reel.Station`: properties at one point (including the two symmetries'
  exact zeros and KT invertibility on hitting torque zero).
* `Tone.Deck`: station, joint lifts, arcs, etc., on the whole region of
  prospective zeros.
* `Tone.Developed`: for later, the excursion made out of these stations.
-/

namespace OAI.MathematicalPhysics.VacuumCollapse.SmoothBranching.ADS.Wave.Mem

set_option autoImplicit false
set_option genSizeOf false
set_option genInjectivity false

@[expose] public section
noncomputable section

open ZoomCalc Ultra WGeo Hart

variable [Request] [Design] [Book] [Block] [Loom] [Prime]
variable [Through] [Limit] [Selection] [Hart.Theory]

namespace Reel

open Tone

variable (p : Reel)

/-- Offset from the asymmetric stress root in the tuning coordinate. -/
def ζ : K :=
  K.sqrt p.Λ * (p.z - Hart.Theory.root p.freq)

/-- Longitude input. -/
def hue : K → K := p.light p.bodyW

def pose (α : K) : KS3 := KS3.az α * p.frm

def front (α : K) : Seat := p.seat p.bodyW (p.pose α) (α • p.wind)

variable (α : K)

/-- True chart displacement. -/
def drift : Vars := (p.front α).solve p.meter

def target : Vars := (p.front α).atZ (p.drift α)

def stem : Stem := (p.front α).ember false (p.drift α)

/-- Coefficient of the final rotation column. -/
def knob : K := (p.front α).heat (p.drift α) 1 3

def stress : K := (p.stem α).toBud.stress

/-- Endpoint regions. -/
def Finish (vert : K) : Prop :=
  p.ζ ≲ₖ 1 ∧
    ((p.w = mon (-1+a₀/2) ∧ 0.4 ≤ p.c ∧ Price (a₀/5) p.j) ∨
     (vert = 0 ∧ 0.2 ≤ p.s ∧ p.k / K.sqrt p.Λ ∈ Set.Icc 1e-7 1e7 ∧
        |p.j * p.k| ≤ 1e20 ∧ |p.w| ≤ 1e7 * K.sqrt p.Λ))

/-- External-field torque formula, at zero azimuth. -/
def gust : K :=
  let x := p.stem 0
  (-p.beta) * x.toBud.Ω 0 + whisk (Pi.single 1 (-1)) Prime.stem.W x.toBud.ρ

structure Station : Prop where
  reach : p.Reach
  cloth : p.Cloth p.bodyW
  canvas : Canvas p.hue
  base : p.BaseOK p.hue
  axial (φ) : p.hue φ = E p.s φ / p.σ
  stage : p.Stage p.bodyW (p.pose α) (α • p.wind)
  head : (p.front α).Head p.meter true
  resolution : (p.front α).Resolution p.meter
  hot : (p.front α).Hot false p.r p.sat (p.drift α)
  ears : (p.stem α).ears = p.wire 0 p.mass
  balance :
    ∑ i ∈ Finset.univ.erase 0, (p.front α).β i * (p.stem α).ears i = p.σ * p.j
  mass : (p.stem α).σ = p.σ
  w : (p.stem α).w = p.beta • axisZ
  W : (p.stem α).W = Prime.stem.W
  active (i) : (p.front α).Active i ↔ p.Active i
  sat : (p.front α).Active 0 ↔ p.ts ≠ 0
  ears_sat : p.ts ≠ 0 → (p.stem α).ears 0 = 1
  flag {i} : (p.front α).Active i → |p.flag i| = 1
  width {q} :
    (p.stem α).can.Fits q ↔ Low q p.ell ∧ (p.ts ≠ 0 → Low q (p.ts*p.ell))
  wind (i) : IntK (p.wind i / 2)
  wind_zero {i} : ¬(p.front α).Active i → p.wind i = 0
  wind_price : Price (-3) p.wind
  ready : (p.stem α).Ready false p.r
  turn (θ) : p.stem (α+θ) = (p.stem α).turn p.wind θ
  drift : p.drift α = p.drift 0
  stress : p.stress α = p.stress 0
  knob : p.knob α = p.knob 0
  gap : (p.stem α).G + p.knob α • (p.stem α).geoCol 1 3 = 0
  gust : p.knob α = p.gust
  pole : p.s = 0 → (p.stem α).Pole p.wind
  pole_zero : p.s = 0 → p.knob α = 0 ∧ p.stress α = 0
  half_zero : p.w = 0 → p.c = 0 → p.knob α = 0 ∧ p.stress α = 0
  flip : {p with s := -p.s}.Reach → {p with s := -p.s}.stress α = p.stress α
  dial : p.knob 0 = 0 → (p.front α).Dial false p.r p.sat (p.drift α)
  half : (p.stem α).Half false p.r
  perfect : p.knob 0 = 0 → (p.stem α).Perfect false p.r

structure Joint {P R : Type} [Reps P R]
    (p : P → Reel) (α : P → K) (U : Set P) : Prop where
  wind : LiftsOn (fun a => (p a).wind) U
  front : Seat.Joint (fun a => (p a).front (α a)) U
  drift : Vars.Joint (fun a => (p a).drift (α a)) U
  stem : Stem.Joint (fun a => (p a).stem (α a)) U
  stress : LiftsOn (fun a => (p a).stress (α a)) U
  knob : LiftsOn (fun a => (p a).knob (α a)) U
  back {b : P → Aux} {q : ℝ} :
    (∀ a ∈ U, (p a).knob 0 = 0) → Aux.Joint b U →
    (∀ a ∈ U, Price q (b a)) →
    (∀ a ∈ U, (b a).Fits ((p a).stem (α a)).can false auxTop) →
    ∀ lock, Aux.Joint (fun a => ((p a).stem (α a)).back false lock (b a)) U

structure Path (p : K → Reel) (α : K) : Prop where
  loop : Loop p (fun t => (p t).bodyW)
  hue (φ) : Fog haze 3 1 (fun t => (p t).hue φ)
  slope (φ) : Fog haze 3 (p 0).size (fun t => difZ (p t).hue φ 1)
  baseFog : BaseFog 3 p (fun t => (p t).hue)
  wind : ∀ t ∈ delta, (p t).wind = (p 0).wind
  marks : ∀ t ∈ delta, ((p t).front α).marks = ((p 0).front α).marks
  base : After (fun t => ((p t).front α).base)
  drift : After (fun t => (p t).drift α)
  step : ∀ t ∈ patch,
    Price (a₁ * SmoothBranching.ADS.c 16) (((p t).front α).base.f - ((p 0).front α).base.f)
  pose : Arc (fun t => (p t).pose α)
  spin : Arc (fun t => (p t).spin)

end Reel

namespace Tone

open Reel

class Deck : Prop where
  station {p : Reel} : p.Reach → ∀ α, p.Station α
  joint {P R : Type} [Reps P R] {U : Set P} {p : P → Reel} {α : P → K} :
    (∀ a ∈ U, (p a).Reach) → LiftsOn p U → LiftsOn α U → Reel.Joint p α U
  path {p : K → Reel} : Sweep 3 p → ∀ α, Reel.Path p α
  micro {p : K → Reel} {α : K → K} :
    Sweep 3 p → Arc α → (∀ t ∈ delta, Price 500 (α t - α 0)) →
    Arc (fun t => (p (mon 1000*t)).stem (α t))

open Palette

/-- How the excursion arises from stations. -/
structure Exposure [Palette] (q : Port) (t σ : K) (p : Reel) : Prop where
  reach : p.Reach
  ell : p.ell = q.ell
  ts : p.ts = q.ts
  mass : p.σ = σ
  stem (α) : (go q t σ α).stem = p.stem α
  beta (α) : (go q t σ α).beta = p.beta
  wind (α) : (go q t σ α).wind = p.wind
  s (α) : (go q t σ α).s = p.s
  c (α) : (go q t σ α).c = p.c
  knob : p.knob 0 = 0
  stress : p.stress 0 = 0
  bound : p.ζ ≲ₖ 1
  finish : t = 1 → p.Finish q.vert

class Developed [Palette] : Prop where
  get {q : Port} {t σ} :
    q.Admits → t ∈ road → σ ∈ pond → ∃ p, Exposure q t σ p

end Tone

end
end

end OAI.MathematicalPhysics.VacuumCollapse.SmoothBranching.ADS.Wave.Mem
