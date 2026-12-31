module

public import OAI.NumberTheory.Langlands.ArithmeticIntersections.Measurements.SpectrumAPI

/-!
# Spectral assembly over a raw valuation world

Interface for the results in the Assembly directory (Paper 1 Measurements,
parts of sections Y, X, W). The statement is `Theorem` at the end. Here
are the main ingredients:

* `Data`, `Law`: raw input. Not saturated; one live-signal algebra per time,
  with world extensions and estimates.
* `Model`, `Model.Good`: assembled spectra, including how they depend
  functorially on worlds, untilted copying both ways (one way only on
  octaves, as needed downstream), upgrade costs and representation of support.
  Compatibility of representatives with renaming; vertical transport on cells.
* `Model.spectrum` exports to `Spectrum` over each proper world.

-/

@[expose] public section

noncomputable section

open MeasureTheory Filter
open scoped RealInnerProductSpace ENNReal

namespace OAI.NumberTheory.Langlands.ArithmeticIntersections.Measurements.Vertical.Assembly

variable {p : ℕ} [Fact p.Prime] {N L : Type}

/-! ## Input: raw valuation world -/

/-- The raw valuation world.

`W` is the world preorder. `Cost u v c` means extension `u` to `v` with
budget `c`, possibly just an upper bound. Cost zero is called free.

`Z` is a global ring of signal expressions; it doesn't depend on the world.
`Live w t` means live **and usable** (valuation > -∞). `Read w y x b`
is only used on usable expressions (at *some* time); the reading to
intercept b, at book site y, of signal x. At the live site itself this
is precisely to have valuation ≥ b.

`Holds` refers to attainable holding (our `bit` only has to be made live
*after* a free extension). `sc` represents scalars up to null.

`Rename` allows moving acquisitions of `Cost` into world extensions.
-/
structure Data (p : ℕ) [Fact p.Prime] (N L : Type) where
  W : Type
  [order : Preorder W]
  Cost : W → W → ℝ → Prop
  Z : Type
  [ring : CommRing Z]
  Live : W → ℝ → Z → Prop
  Read : W → Book N → Z → ℝ → Prop
  Holds : W → Book N → Set L → Prop
  bit : Set L → Z
  sc : Cp p → Z
  Rename : Type
  renameW : Rename → W → W
  renameZ : Rename → Z →+* Z
  Fixes : Rename → W → Prop

attribute [instance] Data.order Data.ring

/-- Affine price/threshold or ray increment. -/
abbrev Price := Plane × ℝ

def eval (f : Price) (q : Plane) : ℝ := ⟪f.1, q⟫ + f.2

def region (s : Finset Price) : Set Plane := {z | ∀ f ∈ s, eval f z < 0}

namespace Data
variable (d : Data p N L)

/-- A price has been secured (read) in this apartment, with vertical origin 0. -/
def Secured (w : d.W) (a : Apt N) (x : d.Z) (f : Price) : Prop :=
  d.Read w (a.site f.1) x f.2

/-- Raw ray (direction in the recession cone of secured prices). -/
def Ray (w : d.W) (a : Apt N) (x : d.Z) (f : Price) : Prop :=
  ∃ g : Price, ∀ r : ℝ, 0 ≤ r → d.Secured w a x (g + r • f)

/-- Live and value at least b. -/
def Val (w : d.W) (t : ℝ) (x : d.Z) (b : ℝ) : Prop :=
  d.Live w t x ∧ d.Read w (0,t) x b

/-- Live with infinite value. -/
def Null (w : d.W) (t : ℝ) (x : d.Z) : Prop := ∀ b, d.Val w t x b

/-- Strong raw vertical ray condition toward the right. -/
def Right (w : d.W) (t : ℝ) (x : d.Z) (b c : ℝ) : Prop :=
  ∀ s ≥ t, d.Val w s x (b - (s-t)*c)

/-- Strong raw vertical ray condition toward the left. -/
def Left (w : d.W) (t : ℝ) (x : d.Z) (b c : ℝ) : Prop :=
  ∀ s ≤ t, d.Val w s x (b - (s-t)*c)

/-- Raw signal with bounded vertical spectrum. -/
def Compact (w : d.W) (x : d.Z) : Prop :=
  ∃ t b c C, d.Left w t x b c ∧ d.Right w t x b C

/-- Free extension. -/
abbrev Free (u v : d.W) := d.Cost u v 0

end Data

/-- Basic operations of the raw valuation world. -/
class BaseLaw (d : Data p N L) : Prop where
  -- Extension with budgets
  cost_le {u v r} : d.Cost u v r → u ≤ v
  cost_mono {u v r s} : d.Cost u v r → r ≤ s → d.Cost u v s
  cost_refl {u} : d.Free u u
  cost_trans {u v w r s} : d.Cost u v r → d.Cost v w s → d.Cost u w (r+s)
  live_ext {u v t x} : u ≤ v → d.Live u t x → d.Live v t x
  read_ext {u v t x y b} :
    d.Live u t x → u ≤ v → d.Read u y x b → d.Read v y x b
  /-- Reflection from arbitrarily small cost. -/
  read_reflect {u t x y b} : d.Live u t x →
    (∀ ε : ℝ, 0 < ε → ∃ v, d.Cost u v ε ∧ d.Read v y x b) →
    d.Read u y x b

  -- Signal operations
  live_has {w t x} : d.Live w t x → ∃ b, d.Read w (0,t) x b
  live_neg {w t x} : d.Live w t x → d.Live w t (-x)
  live_add {w t x y} : d.Live w t x → d.Live w t y → d.Live w t (x+y)
  live_mul {w t x y} : d.Live w t x → d.Live w t y → d.Live w t (x*y)
  read_neg {w t x y b} : d.Live w t x → d.Read w y x b → d.Read w y (-x) b
  read_mul {w t x z y b c} : d.Live w t x → d.Live w t z →
    d.Read w y x b → d.Read w y z c → d.Read w y (x*z) (b+c)
  read_mono {w t x y b c} :
    d.Live w t x → d.Read w y x b → c ≤ b → d.Read w y x c

  -- Vertical valuation and live algebra
  val_add {w t x z b} : d.Val w t x b → d.Val w t z b → d.Val w t (x+z) b
  val_pow {w t x} {k : ℕ} {b : ℝ} : d.Live w t x → k ≠ 0 →
    d.Val w t (x^k) (k*b) → d.Val w t x b

  -- Scalars
  live_sc {w t c} : d.Live w t (d.sc c)
  read_sc {w y c b} : Grade c b → d.Read w y (d.sc c) b
  sc_zero : d.sc 0 = 0
  sc_one : d.sc 1 = 1
  sc_add (w t c c') : d.Null w t (d.sc (c+c') - (d.sc c + d.sc c'))
  sc_mul (w t c c') : d.Null w t (d.sc (c*c') - (d.sc c * d.sc c'))

  -- Reading geometry
  isClosed_secured {w t x} (h : d.Live w t x) (a) : IsClosed {f | d.Secured w a x f}
  convex_secured {w t x} (h : d.Live w t x) (a) : Convex ℝ {f | d.Secured w a x f}

/-- Add increments and vertical splitting. -/
class CoreLaw (d : Data p N L) : Prop extends BaseLaw d where
  /-- Increment bound. A new reading, dominated at zero frequency, costs
  at most (with arbitrary slack) the integral of the positive excess
  over one secured price, integrated only on the rays' open polyhedron.
  May be used with no rays (`s = ∅`), or even with empty open polyhedron. -/
  increment {w t x} (hx : d.Live w t x) {a} {s : Finset Price}
    (hn : ∀ h ∈ s, h.1 ≠ 0)
    (hs : ∀ h ∈ s, d.Ray w a x h)
    (f : Price) {g} (hg : d.Secured w a x g)
    (hz : ∃ k, d.Secured w a x k ∧ f.2 ≤ k.2)
    {r : ℝ}
    (hr : ∫⁻ q in region s, ENNReal.ofReal (eval f q - eval g q) ∂(Λ Plane) < ENNReal.ofReal r) :
    ∃ v, d.Cost w v r ∧ d.Secured v a x f

  /-- Literal vertical splitting with bounds. -/
  vertical {w t x b} (hx : d.Val w t x b) {c : ℝ} (hc : c ≠ 0) :
    ∃ v, d.Free w v ∧ ∃ y, d.Right v t y b c ∧ d.Left v t (x - y) b c

/-- Complete input laws of the raw valuation world. -/
class Law (d : Data p N L) : Prop extends CoreLaw d where
  -- Renaming and amalgamation
  rename_le (ρ) : Monotone (d.renameW ρ)
  rename_cost (ρ) {u v r} :
    d.Cost u v r → d.Cost (d.renameW ρ u) (d.renameW ρ v) r
  rename_live (ρ) {u t x} :
    d.Live u t x → d.Live (d.renameW ρ u) t (d.renameZ ρ x)
  rename_read (ρ) {u t x y b} : d.Live u t x → d.Read u y x b →
    d.Read (d.renameW ρ u) y (d.renameZ ρ x) b
  rename_bit (ρ e) : d.renameZ ρ (d.bit e) = d.bit e
  fixes_le {ρ u} : d.Fixes ρ u → u ≤ d.renameW ρ u
  fixes_mono {ρ u v} : u ≤ v → d.Fixes ρ v → d.Fixes ρ u
  fixes_old {ρ u t x} : d.Fixes ρ u → d.Live u t x →
    d.Null (d.renameW ρ u) t (d.renameZ ρ x - x)
  /-- Replay any affordable acquisition after an extension by moving to fresh names. -/
  replay {w u v r} : d.Cost w u r → w ≤ v →
    ∃ ρ z, d.Fixes ρ w ∧ d.renameW ρ u ≤ z ∧ d.Cost v z r

  -- Two diagonal properties
  /-- Countable chains of free extensions admit free upper bounds. -/
  chain_free (f : ℕ → d.W) (h : ∀ n, d.Free (f n) (f (n+1))) :
    ∃ w, ∀ n, d.Free (f n) w
  /-- Raw bounded sequence with obligations against each fixed earlier term:
  possible to diagonalize. This is only required at a single world and time,
  and only for the property of being close in valuation at affordable cost. -/
  diagonal {w t} (x : ℕ → d.Z) (b : ℝ) (hx : ∀ i, d.Val w t (x i) b)
    (vf budget : ℕ → ℝ)
    (h : ∀ i j, i ≤ j →
      ∃ v, d.Cost w v (budget i) ∧ d.Val v t (x j - x i) (vf i)) :
    ∃ z, d.Val w t z b ∧ ∀ i, ∃ v, d.Cost w v (budget i) ∧ d.Val v t (z - x i) (vf i)

  -- Addition, horizontal splitting
  read_add {w x z y b} : d.Compact w x → d.Compact w z →
    d.Read w y x b → d.Read w y z b → d.Read w y (x+z) b
  /-- Apartment splitting on compact signals. Asymmetric statement:
  request a summand for the ray cutting off zero. No valuation guarantee
  needed: uniqueness and compatibility will follow from secant bootstrap. -/
  split {w x} (hx : d.Compact w x) (a) {h : Price} (hd : h.1 ≠ 0) (hb : 0 < h.2) :
    ∃ v, d.Free w v ∧ ∃ y,
      d.Compact v y ∧ d.Ray v a y h ∧ d.Ray v a (x - y) (-h)

  -- Bits and copying
  holds_ext {u v y e} : u ≤ v → d.Holds u y e → d.Holds v y e
  bit_empty : d.bit ∅ = 0
  bit_univ : d.bit Set.univ = 1
  bit_compl (e) : d.bit (eᶜ) = 1 - d.bit e
  bit_inter (e f) : d.bit (e ∩ f) = d.bit e * d.bit f

  /-- Bits held at vertical sites can be realized there. -/
  bit_realize {w t e} : d.Holds w (0,t) e → ∃ v, d.Free w v ∧ d.Live v t (d.bit e)
  read_bit {w y e} : d.Holds w y e → d.Read w y (d.bit e) 0
  holds_empty {w y} : d.Holds w y ∅
  holds_univ {w y} : d.Holds w y Set.univ
  holds_compl {w y e} : d.Holds w y e → d.Holds w y (eᶜ)
  holds_inter {w y e f} : d.Holds w y e → d.Holds w y f → d.Holds w y (e ∩ f)
  convex_holds (w) (a : Apt N) (e) : Convex ℝ {v | d.Holds w (a.site v) e}
  /-- Readings respect addition even on bit-conditioned compact signals. -/
  conditional {w y e} (he : d.Holds w y e) {x z : d.Z}
    (hx : ∃ r s, d.Compact w r ∧ d.Compact w s ∧ x = r + s * d.bit e)
    (hz : ∃ r s, d.Compact w r ∧ d.Compact w s ∧ z = r + s * d.bit e)
    {b} (hr : d.Read w y x b) (hs : d.Read w y z b) :
    d.Read w y (x+z) b
  /-- If the bit can be read through compact approximations. -/
  copy {w t e} (he : d.Holds w (0,t) e) (y : Book N)
    (h : ∀ b : ℝ, 0 < b → ∀ r : ℝ, 0 < r →
      ∃ v, d.Cost w v r ∧ d.Live v t (d.bit e) ∧ ∃ x : d.Z,
        d.Compact v x ∧ d.Val v t (x - d.bit e) b ∧ d.Read v y x 0) :
    d.Holds w y e

/-! ## Output: spectral model -/

/-- A world is proper if the unit cannot have infinite valuation at any time. -/
def Data.Proper (d : Data p N L) (w : d.W) : Prop :=
  ∀ t, ¬d.Null w t 1

/-- A spectral model over the raw valuation world.

An algebra and spectrum at each world and time (including possibly trivial
algebras); compare to `Spectrum` at a fixed proper world.

A live raw signal evaluates to an element. For convenience the interface
uses a total operation; only specified on `d.Live`.
-/
structure Model (d : Data p N L) where
  A : d.W → ℝ → Type 1
  [ring : ∀ w t, NormedCommRing (A w t)]
  [alg : ∀ w t, NormedAlgebra (Cp p) (A w t)]
  [ultra : ∀ w t, IsUltrametricDist (A w t)]
  [complete : ∀ w t, CompleteSpace (A w t)]
  bit (w t) : Set L → A w t
  cuts (w t) : Apt N → CellCuts Plane (A w t)
  rel : {w : d.W} → {s t : ℝ} → A w s → A w t → Prop
  map {u v t} : u ≤ v → A u t →ₐ[Cp p] A v t
  val (w t) : d.Z → A w t

namespace Model

attribute [instance] ring alg ultra complete

variable {d : Data p N L}

/-- The spectrum fields at all worlds (unit norm only required if proper). -/
class SpectrumLaw (M : Model d) : Prop where
  norm_one_le (w t) : ‖(1 : M.A w t)‖ ≤ 1
  normOne {w} (h : d.Proper w) (t) : NormOneClass (M.A w t)
  spectral {w t} (x : M.A w t) {k : ℕ} (hk : k ≠ 0) : ‖x^k‖ = ‖x‖^k
  bit_empty {w₀} (t) : M.bit w₀ t ∅ = 0
  bit_univ {w₀} (t) : M.bit w₀ t Set.univ = 1
  bit_compl {w₀} {t u} (hu : d.Holds w₀ (0,t) u) :
    M.bit w₀ t (uᶜ) = 1 - M.bit w₀ t u
  bit_inter {w₀} {t u v} (hu : d.Holds w₀ (0,t) u) (hv : d.Holds w₀ (0,t) v) :
    M.bit w₀ t (u ∩ v) = M.bit w₀ t u * M.bit w₀ t v
  proj_smul {w₀} {t} (a c) (r : Cp p) (x : M.A w₀ t) :
    (M.cuts w₀ t a).proj c (r • x) = r • (M.cuts w₀ t a).proj c x
  norm_proj_le {w₀} {t} (a c) (x : M.A w₀ t) :
    ‖(M.cuts w₀ t a).proj c x‖ ≤ ‖x‖
  glue {w₀} {t a} {x : M.A w₀ t} {r} {c : Cell Plane} (hc : ¬c.IsCentral)
    (h : ∀ᵐ z : Plane ∂volume, z ∈ c → ∃ d : Cell Plane, z ∈ d ∧ Grade ((M.cuts w₀ t a).proj d x) r) :
    Grade ((M.cuts w₀ t a).proj c x) r
  half_iff {w₀} {t} {a b : Apt N} {v w r} {hr} (h : a.site v = b.site w) (x : M.A w₀ t) :
    (M.cuts w₀ t a).On (Cell.halfCell v r hr) x ↔ (M.cuts w₀ t b).On (Cell.halfCell w r hr) x
  copy {w₀} {t a v u} (hu : d.Holds w₀ (0,t) u)
    (h : ∀ (c : Cell Plane) r, (∀ z ∈ c, r ≤ ⟪v, z⟫) →
      Grade ((M.cuts w₀ t a).proj c (M.bit w₀ t u)) r) :
    d.Holds w₀ (a.atTime t v) u
  copied {w₀} {t} {a : Apt N} {v u} (hu : d.Holds w₀ (0,t) u) (hv : d.Holds w₀ (a.atTime t v) u)
    {c : Cell Plane} {b r} (hb : 0 < b) (hb' : p * b < Real.log p)
    (hc : ∀ z ∈ c, ⟪v, z⟫ ∈ Set.Ioo b (p * b))
    (hr : ∀ z ∈ c, r ≤ ⟪v, z⟫) :
    Grade ((M.cuts w₀ t a).proj c (M.bit w₀ t u)) r
  rel_bit {w₀} {s t u} (hs : d.Holds w₀ (0,s) u) (ht : d.Holds w₀ (0,t) u)
    (a) {c : Cell Plane} (hc : c.CompactVert) :
    M.rel ((M.cuts w₀ s a).proj c (M.bit w₀ s u)) ((M.cuts w₀ t a).proj c (M.bit w₀ t u))
  rel_scalar {w₀} (s t) (r : Cp p) :
    M.rel (algebraMap (Cp p) (M.A w₀ s) r) (algebraMap (Cp p) (M.A w₀ t) r)
  rel_add {w₀} {s t} {x x' : M.A w₀ s} {y y' : M.A w₀ t} :
    M.rel x y → M.rel x' y' → M.rel (x+x') (y+y')
  rel_mul {w₀} {s t} {x x' : M.A w₀ s} {y y' : M.A w₀ t} :
    M.rel x y → M.rel x' y' → M.rel (x*x') (y*y')
  rel_proj {w₀} {s t} {x : M.A w₀ s} {y : M.A w₀ t} (a c) :
    M.rel x y → M.rel ((M.cuts w₀ s a).proj c x) ((M.cuts w₀ t a).proj c y)
  rel_symm {w₀} {s t} {x : M.A w₀ s} {y : M.A w₀ t} : M.rel x y → M.rel y x
  secant {w₀} {s t} {x : M.A w₀ s} {y : M.A w₀ t} (h : M.rel x y) (a)
    {c : Cell Plane} (hc : c.CompactVert) {r r'}
    (hle : ∀ z ∈ c, r' ≤ r - (t-s) * z.im)
    (hx : Grade ((M.cuts w₀ s a).proj c x) r) :
    Grade ((M.cuts w₀ t a).proj c y) r'

/-- Restrict to a single proper world. -/
def spectrum (M : Model d) [SpectrumLaw M] {w : d.W}
    (hw : d.Proper w) : Spectrum p (d.Holds w) where
  A := M.A w
  normOne := SpectrumLaw.normOne hw
  spectral t := ⟨by
    intro x k
    by_cases hk : k = 0
    · have : NormOneClass (M.A w t) := SpectrumLaw.normOne hw t
      simp [hk]
    exact SpectrumLaw.spectral x hk⟩
  bit := M.bit w
  cuts := M.cuts w
  rel := M.rel
  bit_empty := SpectrumLaw.bit_empty
  bit_univ := SpectrumLaw.bit_univ
  bit_compl := SpectrumLaw.bit_compl
  bit_inter := SpectrumLaw.bit_inter
  proj_smul := SpectrumLaw.proj_smul
  norm_proj_le := SpectrumLaw.norm_proj_le
  glue := SpectrumLaw.glue
  half_iff := SpectrumLaw.half_iff
  copy := SpectrumLaw.copy
  copied := SpectrumLaw.copied
  rel_bit := SpectrumLaw.rel_bit
  rel_scalar := SpectrumLaw.rel_scalar
  rel_add := SpectrumLaw.rel_add
  rel_mul := SpectrumLaw.rel_mul
  rel_proj := SpectrumLaw.rel_proj
  rel_symm := SpectrumLaw.rel_symm
  secant := SpectrumLaw.secant

/-- Positive vertical radius for countable truncations. -/
def radius (n : ℕ) : ℝ := n + 1

lemma radius_pos (n : ℕ) : 0 < radius n := by unfold radius; positivity

def band (n : ℕ) : Cell Plane :=
  Cell.halfCell Complex.I (radius n) (radius_pos n).ne' ⊓
    Cell.halfCell (-Complex.I) (radius n) (radius_pos n).ne'

/-- Compatibility of the model with renaming:
if x at w is represented in a world passing through w,
it will still be represented by the corresponding signal
after renaming fixing w. -/
class Invariance (M : Model d) : Prop where
  rename_rep {w v t} {x : M.A w t} {X}
    (hv : w ≤ v) (hx : d.Live v t X) (he : M.map hv x = M.val v t X)
    {ρ} (hf : d.Fixes ρ w) (hr : w ≤ d.renameW ρ v) :
    M.map hr x = M.val (d.renameW ρ v) t (d.renameZ ρ X)

/-- Vertical transport on vertically bounded cells. -/
class Span (M : Model d) : Prop where
  total {w a C s} {x : M.A w s} (hc : Cell.CompactVert C) (hx : (M.cuts w s a).On C x)
    (t : ℝ) : ∃ y : M.A w t, M.rel x y
  unique {w s t} {x : M.A w s} {y y' : M.A w t} : M.rel x y → M.rel x y' → y = y'
  trans {w s t u} {x : M.A w s} {y : M.A w t} {z : M.A w u} :
    M.rel x y → M.rel y z → M.rel x z
  map {w v s t} {x : M.A w s} {y : M.A w t} (h : w ≤ v) :
    M.rel x y → M.rel (M.map h x) (M.map h y)
  common {w s t X} (hs : d.Live w s X) (ht : d.Live w t X)
    (a) {C} (hc : Cell.CompactVert C) :
    M.rel ((M.cuts w s a).proj C (M.val w s X)) ((M.cuts w t a).proj C (M.val w t X))

/-- Output laws. (Extend spectrum fields.) -/
class Good [Law d] (M : Model d) : Prop extends SpectrumLaw M, Invariance M, Span M where
  -- Evaluation
  val_add {w t x y} (hx : d.Live w t x) (hy : d.Live w t y) :
    M.val w t (x+y) = M.val w t x + M.val w t y
  val_mul {w t x y} (hx : d.Live w t x) (hy : d.Live w t y) :
    M.val w t (x*y) = M.val w t x * M.val w t y
  val_sc (w t c) : M.val w t (d.sc c) = algebraMap _ _ c
  grade_val {w t x} (hx : d.Live w t x) (b) :
    Grade (M.val w t x) b ↔ d.Read w (0,t) x b
  val_bit {w t e} (he : d.Holds w (0,t) e) (h : d.Live w t (d.bit e)) :
    M.val w t (d.bit e) = M.bit w t e
  rel_val {w x} (hx : d.Compact w x) (s t) :
    M.rel (M.val w s x) (M.val w t x)

  -- Natural maps
  map_refl {u t} (x : M.A u t) : M.map le_rfl x = x
  map_trans {u v w t} (h : u ≤ v) (k : v ≤ w) (x : M.A u t) :
    M.map k (M.map h x) = M.map (h.trans k) x
  map_val {u v} (h : u ≤ v) {t x} (hx : d.Live u t x) :
    M.map h (M.val u t x) = M.val v t x
  map_bit {u v} (h : u ≤ v) {t e} (he : d.Holds u (0,t) e) :
    M.map h (M.bit u t e) = M.bit v t e
  map_cuts {u v t} (h : u ≤ v) (a c) (x : M.A u t) :
    M.map h ((M.cuts u t a).proj c x) = (M.cuts v t a).proj c (M.map h x)
  norm_map_le {u v t} (h : u ≤ v) (x : M.A u t) : ‖M.map h x‖ ≤ ‖x‖
  norm_map_free {u v t} (h : d.Free u v) (x : M.A u t) :
    ‖M.map (BaseLaw.cost_le h) x‖ = ‖x‖

  /-- Every model element is representable by a live signal after a free extension. -/
  represent {u t} (x : M.A u t) :
    ∃ v, ∃ h : d.Free u v, ∃ y, d.Live v t y ∧ M.map (BaseLaw.cost_le h) x = M.val v t y

  /-- Ray criterion for a cell defined by `s`. -/
  on_val {w x} (hx : d.Compact w x) (t a) (c : Cell Plane)
    (s : Finset Price) (hn : ∀ f ∈ s, f.1 ≠ 0)
    (hc : (c : Set Plane) = region s)
    (hgap : c.IsCentral ∨ (∃ f ∈ s, 0 < f.2)) :
    (M.cuts w t a).On c (M.val w t x) ↔ ∀ f ∈ s, d.Ray w a x f
  on_right {w t x b c} (hx : d.Right w t x b c) (a) (hc : c ≠ 0) :
    (M.cuts w t a).On (Cell.halfCell Complex.I c hc) (M.val w t x)
  on_left {w t x b c} (hx : d.Left w t x b c) (a) (hc : c ≠ 0) :
    (M.cuts w t a).On (Cell.halfCell (-Complex.I) (-c) (neg_ne_zero.mpr hc)) (M.val w t x)
  /-- Truncate to bands to test support. -/
  on_band {w t} (a c) (x : M.A w t) :
    (M.cuts w t a).On c x ↔
      ∀ n, (M.cuts w t a).On c ((M.cuts w t a).proj (band n) x)

  /-- Reading formula for compact signals.
  Works also at zero (include central cells). -/
  read_iff {w x} (hx : d.Compact w x) (t) (a : Apt N) (v b) :
    d.Read w (a.atTime t v) x b ↔
      ∀ (c : Cell Plane) r, (∀ z ∈ c, r ≤ ⟪v,z⟫ + b) →
        Grade ((M.cuts w t a).proj c (M.val w t x)) r
  /-- Cost estimate to improve grade in a noncentral cell. -/
  upgrade {u t} (x : M.A u t) {a} {c : Cell Plane} (hc : ¬c.IsCentral)
    (hon : (M.cuts u t a).On c x) {b} (hx : Grade x b)
    (r) {k} (hk : max (r - b) 0 * (Λ Plane).real c < k) :
    ∃ v, ∃ h : d.Cost u v k, Grade (M.map (BaseLaw.cost_le h) x) r

end Model

/-- Statement of spectral assembly. -/
class Theorem : Prop where
  model {p : ℕ} [Fact p.Prime] {N L : Type} [Nontrivial N] (d : Data p N L) [Law d] :
    ∃ M : Model d, M.Good

end OAI.NumberTheory.Langlands.ArithmeticIntersections.Measurements.Vertical.Assembly
