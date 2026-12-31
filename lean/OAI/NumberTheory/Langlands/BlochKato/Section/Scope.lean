module

public import OAI.NumberTheory.Langlands.RankedBasic

/-!
# Raw specialization windows

For Paper 9 SW S9 and X4 we pass to a common interface for reading
local specialization BTs in ordinary and ray slabs. `Scope` is raw
data on (part of) a lattice `W`, including strip representatives for
a dense collection of generic cuts in `L` (unit total rank). Validity
is expressed by length laws. In particular normalization is already
included. Origins therefore travel at unit speed.

Only expanding shifts need be provided. See `Scope.Room` for the BT completion
at any valid scope.

-/

@[expose] public section

noncomputable section

namespace OAI.NumberTheory.Langlands.BlochKato.Section

/-- Raw strip data, on a sublattice (`Sees`). -/
@[ext]
structure Scope (L W : Type) where
  /-- Scalar line. -/
  base : ℝ → W
  /-- Expansion. -/
  slide : W → ℝ → W
  /-- Strip representative in a base window. -/
  strip : ℝ → ℝ → L → W
  /-- Dense good-for-specialization cuts. -/
  Good : L → Prop
  /-- Points in scope. -/
  Sees : W → Prop
  /-- Longitude or signed length. -/
  height : W → ℝ

namespace Scope

variable {L W : Type} [CompleteLattice L] [Ranked L] [Lattice W] (R : Scope L W)

/-- Directed gap at the reading. -/
def gapAt (u v) := R.height u - R.height (u ⊓ v)

/-- Equality at the reading. For points in scope. -/
def Same (u v : W) : Prop := R.gapAt u v = 0 ∧ R.gapAt v u = 0

/-- Inheritance of the seen sublattice. -/
structure Closed : Prop where
  sees_inf {u v} : R.Sees u → R.Sees v → R.Sees (u ⊓ v)
  sees_sup {u v} : R.Sees u → R.Sees v → R.Sees (u ⊔ v)
  sees_base (t) : R.Sees (R.base t)
  sees_slide {u} (hu : R.Sees u) {t} (ht : 0 ≤ t) : R.Sees (R.slide u t)
  sees_strip {a b} (h : a ≤ b) {x} (hx : R.Good x) : R.Sees (R.strip a b x)

/-- Laws linear in the height. -/
structure Laws : Prop where
  height_mono {u v} (hu : R.Sees u) (hv : R.Sees v) (h : u ≤ v) :
    R.height u ≤ R.height v
  height_mod {u v} (hu : R.Sees u) (hv : R.Sees v) :
    R.height (u ⊔ v) + R.height (u ⊓ v) = R.height u + R.height v
  height_base (t) : R.height (R.base t) = t
  slide_ge {u} (hu : R.Sees u) {t} (ht : 0 ≤ t) : R.gapAt u (R.slide u t) = 0
  slide_gap {u v} (hu : R.Sees u) (hv : R.Sees v) {t} (ht : 0 ≤ t) :
    R.gapAt (R.slide u t) (R.slide v t) = R.gapAt u v
  slide_slide {u} (hu : R.Sees u) {s t} (hs : 0 ≤ s) (ht : 0 ≤ t) :
    R.Same (R.slide (R.slide u s) t) (R.slide u (s+t))
  slide_base (s) {t} (ht : 0 ≤ t) :
    R.Same (R.slide (R.base s) t) (R.base (s+t))
  height_strip {a b} (h : a ≤ b) {x} (hx : R.Good x) :
    R.height (R.strip a b x) = a + (b-a) * rk x
  strip_gap {a b} (h : a ≤ b) {x y} (hx : R.Good x) (hy : R.Good y) :
    R.gapAt (R.strip a b x) (R.strip a b y) ≤ (b-a) * gap x y
  strip_clip {a b c d} (hc : a ≤ c) (h : c ≤ d) (hd : d ≤ b) {x} (hx : R.Good x) :
    R.Same (R.base c ⊔ (R.strip a b x ⊓ R.base d)) (R.strip c d x)
  slide_strip {a b} (h : a ≤ b) {x} (hx : R.Good x) {t} (ht : 0 ≤ t) :
    R.Same (R.slide (R.strip a b x) t) (R.strip (a+t) (b+t) x)

/-- Validity conditions. -/
structure Valid : Prop extends R.Closed, R.Laws where
  rk_top : rk (⊤ : L) = 1
  dense : letI := Ranked.metricSpace L; Dense {x | R.Good x}
  bounded {u} (hu : R.Sees u) :
    ∃ a b, R.gapAt (R.base a) u = 0 ∧ R.gapAt u (R.base b) = 0
  slide_onto {u} (hu : R.Sees u) {t} (ht : 0 ≤ t) :
    ∃ v, R.Sees v ∧ R.Same (R.slide v t) u

end Scope

end OAI.NumberTheory.Langlands.BlochKato.Section
