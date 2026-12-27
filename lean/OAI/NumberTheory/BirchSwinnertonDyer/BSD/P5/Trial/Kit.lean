module

public import OAI.NumberTheory.BirchSwinnertonDyer.BSD.P5.Price
public import OAI.NumberTheory.BirchSwinnertonDyer.BSD.P3.Crop
public import OAI.NumberTheory.BirchSwinnertonDyer.BSD.SharedCat.InfDefs
public import OAI.NumberTheory.BirchSwinnertonDyer.CategoryTheory.Subobject.Defs
public import Mathlib.Analysis.SpecialFunctions.Pow.Real


@[expose] public section
noncomputable section

namespace OAI.NumberTheory.BirchSwinnertonDyer.BSD.P5.Trial

open _root_.OAI.NumberTheory.BirchSwinnertonDyer

open _root_.CategoryTheory CategoryTheory Real BSD.Bound BSD.SharedCat
open scoped ENNReal

universe v u v' u'

-- Both target-category universes are meaningful in Obs (and hence Kit),
-- but appear here only via the overall structure level.
/-- Tests of arrows on sensor images, with a unit of length per sensor.
The intended sensors `s` are prime powers; a test (`N`) groups sensors
and itself has a size (e.g. maximum of log modulus and largest prime). -/
structure Obs (C : Type u) [Category.{v} C] [Preadditive C] where
  Sensor : Type
  D : Sensor → Type u'
  [category : ∀ s, Category.{v'} (D s)]
  [abelian : ∀ s, Abelian (D s)]
  [length : ∀ s, LengthInf (D s)]
  see (s : Sensor) : C ⥤ D s
  [additive : ∀ s, (see s).Additive]
  unit : Sensor → ℝ
  unit_pos (s) : 0 < unit s
  Test : Type
  tests : Test → Set Sensor
  testSize : Test → ℝ

attribute [instance] Obs.category Obs.abelian Obs.length Obs.additive

variable {C : Type u} [Category.{v} C] [Preadditive C]

namespace Obs
variable (E : Obs C) {X Y : C}

/-- Sensor subobjects on `X`. -/
abbrev Subobjects (X : C) := ∀ s, Subobject ((E.see s).obj X)

/-- Maps, at every sensor, from `A` into `B`. -/
def Sends (f : X ⟶ Y) (A : E.Subobjects X) (B : E.Subobjects Y) : Prop :=
  ∀ s, (A s).push ((E.see s).map f) ≤ B s

/-- Maps, at sensors of a test, with bounded defect of sending `A` into `B`.
Includes nonnegativity for convenience. -/
structure Error (N : E.Test) (f : X ⟶ Y) (A : E.Subobjects X) (B : E.Subobjects Y)
    (ε : ℝ) : Prop where
  nonneg : 0 ≤ ε
  le : ∀ s ∈ E.tests N, erk ((A s).arrow ≫ (E.see s).map f ≫ (B s).proj) ≤
    ENNReal.ofReal (E.unit s * ε)

end Obs

/-- Bands, section readings, and other data for trials. -/
structure Kit (C : Type u) [Category.{v} C] [Preadditive C] extends Obs C where
  /-- Axis, e.g. direction label. -/
  Axis : Type
  /-- Axes that can be paired. -/
  Pair : Axis → Axis → Prop
  /-- Arrow supported on the pair. -/
  Supp (x y : Axis) {X Y : C} : (X ⟶ Y) → Prop
  /-- Background finite twist. -/
  Bg : Type
  mass : Bg → ℝ
  /-- Typically absolute mass. -/
  size : Bg → ℝ
  /-- Uniform increase at a fixed finite place. -/
  bump : Bg → ℝ → Bg
  /-- Rank constant for length bounds. -/
  r : ℝ
  /-- Scalar arch slot bands, amplified. -/
  band : Axis → P3.CropSystem C
  /-- Betti readings of sections at twist with finite part `b`, arch pole `-p`,
  physical cutoff `a`; read on depths `[p,t)`. Used with
  `p ≤ mass b` (nonnegative width), `a > 0`, `p ≤ t`. -/
  V (x : Axis) (b : Bg) (a p t : ℝ) : toObs.Subobjects ((band x).piece p t)

namespace Kit
variable (K : Kit C)

abbrev L (x : K.Axis) (p t : ℝ) : C := (K.band x).piece p t

abbrev crop (x : K.Axis) (p t q u : ℝ) : K.L x p t ⟶ K.L x q u :=
  (K.band x).crop p t q u

/-- Basic laws. -/
structure Laws : Prop where
  pair_symm {x y} : K.Pair x y → K.Pair y x
  supp_symm {x y} {X Y : C} {f : X ⟶ Y} : K.Supp x y f → K.Supp y x f
  supp_zero (x y) (X Y : C) : K.Supp x y (0 : X ⟶ Y)
  supp_add {x y} {X Y : C} {f g : X ⟶ Y} :
    K.Supp x y f → K.Supp x y g → K.Supp x y (f + g)
  supp_neg {x y} {X Y : C} {f : X ⟶ Y} : K.Supp x y f → K.Supp x y (-f)
  supp_comp {x y} {X Y Z : C} {f : X ⟶ Y} {g : Y ⟶ Z} :
    K.Supp x y f → K.Supp x y g → K.Supp x y (f ≫ g)
  supp_crop {x y} (h : K.Pair x y) (p t q u) : K.Supp x y (K.crop x p t q u)

  r_nonneg : 0 ≤ K.r
  mass_le (b) : |K.mass b| ≤ K.size b
  mass_bump (b d) : K.mass (K.bump b d) = K.mass b + d
  size_bump (b d) : K.size (K.bump b d) ≤ K.size b + |d|
  bump_zero (b) : K.bump b 0 = b
  bump_add (b d e) : K.bump (K.bump b d) e = K.bump b (d + e)

  shorten (x) {b a p t u} (ha : 0 < a) (hp : p ≤ K.mass b)
    (htu : t ≤ u) (hpt : p ≤ t) (s) :
    (K.V x b a p u s).push ((K.see s).map (K.crop x p u p t)) = K.V x b a p t s
  tail (x) {b a p q t} (ha : 0 < a) (hpq : p ≤ q)
    (hq : q ≤ K.mass b) (hqt : q ≤ t) (s) :
    (K.V x b a p t s).pull ((K.see s).map (K.crop x q t p t)) = K.V x b a q t s
  cutoff (x) {b a c p t} (ha : 0 < a) (hac : a ≤ c) (hp : p ≤ K.mass b) (hpt : p ≤ t) :
    K.V x b a p t ≤ K.V x b c p t
  increase (x) {b d a p t} (ha : 0 < a) (hd : 0 ≤ d) (hp : p ≤ K.mass b) (hpt : p ≤ t) :
    K.V x b a p t ≤ K.V x (K.bump b d) a p t

  len_band (x) {p t} (hpt : p ≤ t) (s) :
    elen ((K.see s).obj (K.L x p t)) ≤ ENNReal.ofReal (K.unit s * (K.r * (t - p)))
  size_V (x) {b a p t} (ha : 0 < a) (hp : p ≤ K.mass b) (ht : K.mass b + a ≤ t) (s) :
    esize (K.V x b a p t s) ≤ ENNReal.ofReal (K.unit s * (K.r * (K.mass b - p + a)))
  size_cutoff (x) {b a c p t} (ha : 0 < a) (hac : a ≤ c) (hp : p ≤ K.mass b)
    (ht : K.mass b + c ≤ t) (s) :
    esize (K.V x b c p t s) ≤ esize (K.V x b a p t s) +
      ENNReal.ofReal (K.unit s * (K.r * (c - a)))

end Kit

/--
Price bound by a function of size and precision. Generally used with size ≥ 1;
we extend the function to all sizes for convenience. Monotonicity only in precision.
-/
structure Radius (r : Rate) where
  fee : ℝ → ℝ → ℝ
  nonneg (v t) : 0 ≤ fee v t
  mono (v) : Monotone (fee v)
  poly : ∃ P : Growth, ∀ v t, fee v t ≤ P (|v| + |t|)
  rays (M : ℝ) : r.Allows id (fun v => fee v (M * pace v))

variable [Price C]

/-- Price within the radius for every precision `t` (loss tolerance `exp (-t)`). -/
def Radius.For {r} (R : Radius r) (v : ℝ) {X Y : C} (f : X ⟶ Y) : Prop :=
  ∀ t, price f (R.fee v t) (exp (-t))

/-- The two variants of trial. -/
inductive Mode
  /-- Ordinary integral, for 04. -/
  | slow
  /-- Accelerated, for 05. -/
  | fast

namespace Kit
variable (K : Kit C)

/-- Uniformly cheap crop. -/
def CheapCrop : Prop :=
  ∃ R : Radius .lin, ∀ {v : ℝ}, 1 ≤ v → ∀ x {p t q u},
    |p| ≤ exp v → |t| ≤ exp v → |q| ≤ exp v → |u| ≤ exp v →
    R.For v (K.crop x p t q u)

/-- Size constraints on a band with a twist and cutoff. -/
structure Fits (v : ℝ) (b : K.Bg) (a p t : ℝ) : Prop where
  cutoff : a ≤ exp v
  inv : a⁻¹ ≤ exp v
  bg : K.size b ≤ exp v
  left : |p| ≤ exp v
  right : |t| ≤ exp v

/-- Extension pulses up to width ratio `B` (depending on size `v`).
Preserves the prefix of duration width minus cutoff. -/
def PulseAt {r} (R : Radius r) (v B : ℝ) : Prop :=
  ∀ {x y}, K.Pair x y → ∀ {N}, K.testSize N ≤ exp v →
  ∀ {b a p t}, K.Fits v b a p t → 0 < a →
  2 * a ≤ K.mass b - p → K.mass b - p ≤ B * a → K.mass b + a ≤ t →
  ∃ f : K.L x p (K.mass b - a) ⟶ K.L x p t,
    K.Supp x y f ∧ R.For v f ∧ f ≫ K.crop x p t p (K.mass b - a) = 𝟙 _ ∧
    K.Error N f ⊤ (K.V x b a p t) (exp (-v))

open Filter

/-- Pulse input. In slow mode, for each fixed ratio bound, available
at sufficiently large size. In fast mode, uniformly through ratio equal to size. -/
def Pulses : Mode → Prop
  | .slow => ∀ B : ℝ, ∃ R : Radius .poly, ∀ᶠ v in atTop, K.PulseAt R v B
  | .fast => ∃ R : Radius .lin, ∀ v, 1 ≤ v → K.PulseAt R v v

/-- Trial at size `v`: a weighted approximate projector through a short reading,
preserving a prefix (times weight). Width in `[β,B]` in cutoff units. -/
def TrialAt (fee : ℝ → ℝ) (v β B : ℝ) (w : ℕ) : Prop :=
  ∀ {x y}, K.Pair x y → ∀ {N}, K.testSize N ≤ exp v →
  ∀ {b a p t}, K.Fits v b a p t → 0 < a →
  β * a ≤ K.mass b - p → K.mass b - p ≤ B * a → K.mass b + β * a ≤ t →
  ∃ f : K.L x p t ⟶ K.L x p t,
    K.Supp x y f ∧ (∀ t', price f (fee t') (exp (-t'))) ∧
    f ≫ K.crop x p t p (K.mass b) = w • K.crop x p t p (K.mass b) ∧
    K.crop x (K.mass b + β * a) t p t ≫ f = 0 ∧
    K.Error N f ⊤ (K.V x b a p t) (exp (-(2 * v))) ∧
    K.Error N (f - w • 𝟙 _) (K.V x b a p t) ⊥ (exp (-(2 * v)))

/-- Trial output.
In slow mode: one denominator base before specifying an upper width.
In fast mode: work-saving factor given by `1 + log r`, with
arbitrarily small power loss in `r` for log weight. -/
def Yields : Mode → Prop
  | .slow => ∃ β : ℝ, 2 ≤ β ∧ ∃ d : ℕ, 0 < d ∧ ∀ B : ℝ,
      ∃ R : Radius .poly, ∃ C : ℝ, ∀ v, ∃ n : ℕ, n ≤ C * pace v ∧
        K.TrialAt (R.fee v) v β B (d ^ n)
  | .fast => ∃ β : ℝ, 2 ≤ β ∧ ∀ B : ℝ, ∀ ε : ℝ, 0 < ε →
      ∃ R : Radius .lin, ∃ C : ℝ, 1 ≤ C ∧ ∀ v r : ℝ, 1 ≤ r → r ≤ v →
        ∃ w : ℕ, 0 < w ∧ log w ≤ C * v * r ^ ε ∧
        K.TrialAt (fun t => v / (1 + log r) * R.fee v t) v β B w

end Kit
end OAI.NumberTheory.BirchSwinnertonDyer.BSD.P5.Trial
