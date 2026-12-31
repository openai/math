module

public import OAI.MathematicalPhysics.VacuumCollapse.SmoothBranching.ADS.Ext.BStaveCore

/-!
# Constructing the warp

A tool for making a stave, specifically its warp. See ADS bchirp,
*The phases of a single family*, and `Stave.Core`, `Stave.Law`.

On each ruling we want two strictly increasing coordinates `r` and `y`,
calibrated so that if `w` denotes the primitive of half the inverse
screen metric, and `p,q` certain matrices, then
`y = w:q` and `(w:p)' = r (w:q)'`.
This just needs to hold on relevant intervals. `r` is the **slope**;
`y` corresponds to evaluating `g` at that slope.

Off these intervals we have to maintain monotonicity and quantitative
bounds. Here is one way to do it, prescribing as data the two **rates**
(derivatives in ruling time). In particular one can extend rates by a
fade to 1. We also prescribe the slope at time 0; we'll set `y` and the
Legendre value to zero there (as if `w` vanishes there).

We charge a multiple of the basic fee for analytic width of rates,
their sizes/reciprocals, etc. We preserve the specific distortion
control: the ratio of rates can be priced between 0 and a distortion
cost, and this holds then for the resulting secants of `g`.

API: `Fiddle.Theory`. This gives facts about the warp constructed from
the `Fiddle` data, lemmas supporting calibration, and a real renderer
to compute the warp data from rate data.
-/

namespace OAI.MathematicalPhysics.VacuumCollapse.SmoothBranching.ADS.Ext

set_option autoImplicit false
set_option genSizeOf false
set_option genInjectivity false

@[expose] public section

noncomputable section

open DSL Ultra ZoomCalc

/-- Rate data. Include the guards (`plus`, `minus`) in ruling time. -/
structure Fiddle (A : Type) where
  anchor : Launch A → A
  dr : Coord A → A
  dy : Coord A → A
  plus : Coord A → A
  minus : Coord A → A

namespace Fiddle

variable [Zoom]

/-! ## The construction -/

section
variable (f : Fiddle K)

/-- Slope. -/
def r (a : Coord K) : K := f.anchor a.1 + ∫ᶻ s in 0..a.2, f.dr (a.1, s)

/-- Value of `g` at slope, for calibration with `w:q`. -/
def y (a : Coord K) : K := ∫ᶻ s in 0..a.2, f.dy (a.1, s)

/-- For calibration with `w:p`. -/
def x (a : Coord K) : K := ∫ᶻ s in 0..a.2, f.r (a.1, s) * f.dy (a.1, s)

/-- Inversion. -/
def aff (a : Coord K) : K := Function.invFun (fun s => f.r (a.1, s)) a.2

/-- Warp built from the data. -/
def warp : Warp K where
  slope := f.r
  aff := f.aff
  g a := f.y (a.1, f.aff a)
  plus a := f.plus (a.1, f.aff a)
  minus a := f.minus (a.1, f.aff a)

/-- Legendre value, in slope coordinates. -/
def leg (a : Coord K) : K := a.2 * f.warp.g a - f.x (a.1, f.aff a)

end

/-! ## Hypotheses -/

variable {ρ : Type}
local notation "V" => (ρ → K)

/-- Prices and distortion on two rates. -/
structure Speeds (δ cost : ℝ) (dr dy : K) : Prop where
  dr_pos : 0 < dr
  dy_pos : 0 < dy
  dr_price : Price (-δ) dr
  dy_price : Price (-δ) dy
  dr_low : Low δ dr
  dy_low : Low δ dy
  ratio : Price 0 (dy / dr)
  ratio_low : Low cost (dy / dr)

/-- Snapshot part of rate laws. -/
structure Legal (δ cost : ℝ) (f : Fiddle K) : Prop where
  anchor (l) : Price (-δ) (f.anchor l)
  speeds (a) : Speeds δ cost (f.dr a) (f.dy a)
  tails {a : Coord K} : ¬ Price (-δ) a.2 → f.dr a = 1 ∧ f.dy a = 1
  plus (a) : f.plus a ∈ Set.Icc 0 1
  minus (a) : f.minus a ∈ Set.Icc 0 1
  antitone_plus (l) : Antitone (fun s => f.plus (l, s))
  monotone_minus (l) : Monotone (fun s => f.minus (l, s))

/-- Rate laws including joint regularity. -/
structure Quality (δ cost : ℝ) (f : V → Fiddle K) : Prop where
  nonneg : 0 ≤ δ
  legal (v) : (f v).Legal δ cost
  anchor : UniformZ δ (fun z : V × Launch K => (f z.1).anchor z.2)
  dr : UniformZ δ (fun z : V × Coord K => (f z.1).dr z.2)
  dy : UniformZ δ (fun z : V × Coord K => (f z.1).dy z.2)
  plus : UniformZ δ (fun z : V × Coord K => (f z.1).plus z.2)
  minus : UniformZ δ (fun z : V × Coord K => (f z.1).minus z.2)

/-- Deck compatibility. -/
structure Deck (c : Chart K) (f : Fiddle K) : Prop where
  snd {a b} : c.Same a b → a.2 = b.2
  anchor {a b} : c.Same a b → f.anchor a.1 = f.anchor b.1
  dr {a b} : c.Same a b → ∀ s, f.dr (a.1, s) = f.dr (b.1, s)
  dy {a b} : c.Same a b → ∀ s, f.dy (a.1, s) = f.dy (b.1, s)
  plus {a b} : c.Same a b → ∀ s, f.plus (a.1, s) = f.plus (b.1, s)
  minus {a b} : c.Same a b → ∀ s, f.minus (a.1, s) = f.minus (b.1, s)

/-- Criterion for calibration up to time `a.2`. Intended `Y = w:q`,
`X = w:p`, `R` target slope ratio. -/
structure Match (f : Fiddle K) (a : Coord K) (R Y X : K → K) : Prop where
  lifts_r : LiftsOn R (Set.uIcc 0 a.2)
  lifts_y : LiftsOn Y (Set.uIcc 0 a.2)
  lifts_x : LiftsOn X (Set.uIcc 0 a.2)
  anchor : R 0 = f.anchor a.1
  y_zero : Y 0 = 0
  x_zero : X 0 = 0
  r : ∀ s ∈ Set.uIcc 0 a.2, HasDifZ R s 1 (f.dr (a.1, s))
  y : ∀ s ∈ Set.uIcc 0 a.2, HasDifZ Y s 1 (f.dy (a.1, s))
  x : ∀ s ∈ Set.uIcc 0 a.2, HasDifZ X s 1 (R s * f.dy (a.1, s))

/-- Representation of the rates. -/
structure Renders (f : Fiddle K) (g : Hy (Fiddle ℝ)) : Prop where
  anchor : Models f.anchor g.anchor
  dr : Models f.dr g.dr
  dy : Models f.dy g.dy
  plus : Models f.plus g.plus
  minus : Models f.minus g.minus

/-! ## Results -/

/-- Snapshot results at width `w`. -/
structure Rich (w : ℝ) (f : Fiddle K) : Prop where
  legal {c} : f.Deck c → f.warp.Legal c
  g_price (l) {y} : Price 0 y → Price (-w) (f.warp.g (l, y))
  leg_price (l) {y} : Price 0 y → Price (-w) (f.leg (l, y))
  dif_leg (a) : difZ f.leg a (0, 1) = f.warp.g a
  deck_g {c} : f.Deck c → ∀ {a b}, c.Same a b →
    ∀ y, f.warp.g (a.1, y) = f.warp.g (b.1, y)
  deck_leg {c} : f.Deck c → ∀ {a b}, c.Same a b →
    ∀ y, f.leg (a.1, y) = f.leg (b.1, y)

  dif_slope (a) : difZ f.warp.slope a (0, 1) = f.dr a
  stretch (a) : difZ f.warp.aff (f.warp.bend a) (0, 1) = (f.dr a)⁻¹
  ratio (a) : difZ f.warp.g (f.warp.bend a) (0, 1) = f.dy a / f.dr a
  g (a) : f.warp.g (f.warp.bend a) = f.y a
  leg (a) : f.leg (f.warp.bend a) = f.r a * f.y a - f.x a
  plus (a) : f.warp.plus (f.warp.bend a) = f.plus a
  minus (a) : f.warp.minus (f.warp.bend a) = f.minus a

  calibrate {a R Y X} : f.Match a R Y X →
    R a.2 = f.warp.slope a ∧
    Y a.2 = f.warp.g (f.warp.bend a) ∧
    X a.2 = f.warp.slope a * f.warp.g (f.warp.bend a) - f.leg (f.warp.bend a)

/-- Family results at width `w`. -/
structure Good (w cost : ℝ) (f : V → Fiddle K) : Prop where
  rich (v) : (f v).Rich w
  leg : UniformZ w (fun z : V × Coord K => (f z.1).leg z.2)
  warp {c : V → Chart K} : (∀ v, (f v).Deck (c v)) → Warp.Quality w cost c (fun v => (f v).warp)

/-- Real renderer type. -/
structure Renderer where
  warp : Fiddle ℝ → Warp ℝ
  leg : Fiddle ℝ → Coord ℝ → ℝ

/-- Correctness: uses a rendering of just the snapshot input. -/
structure Renderer.Valid (t : Renderer) : Prop where
  valid : ∀ [Zoom] {ρ : Type} [Finite ρ] {δ cost : ℝ} {f : (ρ → K) → Fiddle K},
    Quality δ cost f → ∀ {v} {g : Hy (Fiddle ℝ)}, (f v).Renders g →
    (f v).warp.Renders (t.warp g) ∧ Models (f v).leg (t.leg g)

class Theory : Prop where
  good : ∀ [Zoom] {ρ : Type} [Finite ρ] {δ cost w : ℝ} {f : (ρ → K) → Fiddle K},
    Quality δ cost f → 8 * δ ≤ w → Good w cost f
  renderer : ∃ t : Renderer, t.Valid

  /-- Fade rates to 1. -/
  fade : ∀ [Zoom] {δ cost : ℝ} {t dr dy : K},
    0 ≤ δ → 0 ≤ cost → t ∈ Set.Icc 0 1 → (t ≠ 0 → Speeds δ cost dr dy) →
    Speeds δ cost (t * dr + (1 - t)) (t * dy + (1 - t))

namespace Quality
export Theory (good)
end Quality

end Fiddle

end
end

end OAI.MathematicalPhysics.VacuumCollapse.SmoothBranching.ADS.Ext
