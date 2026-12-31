module

public import OAI.MathematicalPhysics.VacuumCollapse.SmoothBranching.ADS.Ext.T.Glide.Regular
public import OAI.MathematicalPhysics.VacuumCollapse.SmoothBranching.ADS.Config
public import Mathlib.Algebra.MvPolynomial.Eval
public import OAI.MathematicalPhysics.VacuumCollapse.SmoothBranching.ADS.ZoomCalc.ExteriorBaseLift

/-!
# The determinant-test interface

This file is vocabulary connecting

* the axial reduction on an annular step (ADS `dann` at eq.
  F chapter D, in particular §D5), and
* the opening of the launch pockets (ADS `tglide`).

We formulate genericity requirements on the pilot. We can use
any **finite** list of tests (fixed at Design). Each is a **monic**
real polynomial in a frequency; its coefficients can depend
polynomially on the local metric jet and cosmological term, in an
**adapted chart** normalized at the point in question.

The freedom of this chart matters: in computing the tested polynomial
we do **not** need e.g. the higher derivatives of glider
coordinates, only local data. It suffices to have coordinates tangent
to the rim at the center and adapted to the Killing pair exactly.
See `Fair`. There is also a little freedom in the choice of physical
length unit used in this normalization.

`Ready` asks for such charts at patch centers throughout the pockets
(we use only the central part in depth). The values of the tests,
for *nonzero* axial frequencies of the relevant lattice, must be
bounded away from zero at a prescribed price.

## Conventions

* Pocket coordinates, chart coordinates and longitude as in
  `T.Glide.Regular`. Here "adapted chart" is local; we **input**
  adapted coordinates to get pocket coordinates.
* Tangent basis in the adapted chart at zero orthonormal, order
  time/axial/active/tangent. We disambiguate signs by closeness to
  the pocket basis; e.g. "active" points toward **increasing** depth.

* Frequencies are angular frequencies (no factor `2π` in the
  exponent if using complex exponential). Lattice is specified by
  a frequency spacing in computational longitude (e.g. `1`), not
  the scaled pocket-coordinate frequency.
-/

namespace OAI.MathematicalPhysics.VacuumCollapse.SmoothBranching.ADS.Ext.D.E.Touch

set_option autoImplicit false
set_option genSizeOf false
set_option genInjectivity false

@[expose] public section

noncomputable section

open ZoomCalc T.Glide

/-! ## Design requirements -/

/-- Polynomial variables: cosmological term and metric jets at the origin of
adapted coordinates. Derivatives specified by words in coordinate directions. -/
abbrev GermVar := Option ((Σ n : ℕ, Fin n → Fin 4) × Fin 4 × Fin 4)

structure Test where
  poly : Polynomial (MvPolynomial GermVar ℝ)
  monic : poly.Monic

def Test.value {R : Type} [CommSemiring R] [Algebra ℝ R] (t : Test) (g : GermVar → R)
    (ξ : R) : R :=
  t.poly.eval₂ (MvPolynomial.aeval g).toRingHom ξ

/-- Test battery fixed before the fine exponents or steps. -/
class Battery [Request] [Design] where
  tests : List Test

/-! ## Adapted charts -/

variable [Zoom]

structure Chart where
  ratio : K
  coord : KV 4 → KV 4

namespace Chart

/-- Physical length unit. -/
def scale (c : Chart) (b : Ann K) : K := c.ratio * b.pocketUnit

/-- Metric in adapted chart at its own length unit. -/
def metric (c : Chart) (b : Ann K) (y : KV 4) : KMat 4 4 :=
  (c.ratio ^ 2)⁻¹ • T.Glide.pull b.gPocket c.coord y

/-- Cosmological term in adapted units. -/
def cosmo (c : Chart) (b : Ann K) (lam : K) : K := c.scale b ^ 2 * lam

def germ (c : Chart) (b : Ann K) (lam : K) : GermVar → K
  | none => c.cosmo b lam
  | some (⟨n, word⟩, i, j) =>
    iterZ n (fun y => c.metric b y i j) 0 (fun k => Pi.single (word k) 1)

/-- Jacobian at zero. -/
def frame (c : Chart) : KMat 4 4 := T.Glide.jac c.coord 0

/-- Convert frequency in computational longitude to frequency in axial coordinate
(using that row one of `b.pocket` is `pocketUnit / 3` times the second coordinate). -/
def frequency (c : Chart) (b : Ann K) (k : K) : K :=
  k * (b.pocketUnit / 3) * c.frame 1 1

end Chart

structure Fair (b : Ann K) (w : ℝ) (u : KV 4) (c : Chart) : Prop where
  origin : c.coord 0 = u
  ratio : |c.ratio - 1| ≤ 1/1000
  hol : Hol c.coord (disc w 0)
  size : ∀ y ∈ disc w 0, Price 0 (c.coord y)
  ortho : c.metric b 0 = keta 4
  frame : ∀ i j, |(c.frame - 1) i j| ≤ 1/100
  slide_eq {y : KV 4} {t z : K} : y ∈ disc w 0 → slide t z y ∈ disc w 0 →
    c.coord (slide t z y) = slide (t * c.frame 0 0) (t * c.frame 1 0 + z * c.frame 1 1)
      (c.coord y)
  tangent : c.frame 2 3 = 0

structure Pass (tests : List Test) (b : Ann K) (lam mz : K) (w : ℝ) (c : Chart) : Prop where
  low : ∀ t ∈ tests, ∀ n : K, n ≠ 0 → IntK n →
    Low w (t.value (c.germ b lam) (c.frequency b (mz * n)))

/-! ## Requirement on pockets -/

def centers (b : Ann K) (w : ℝ) : Set (KV 4) :=
  {u | u 0 = 0 ∧ u 1 = 0 ∧ High w (u 2) ∧ b.Pocket (u 3 / b.a) ∧ |u 3 / b.a| ≤ 100}

structure Family (tests : List Test) (b : Ann K) (lam mz : K) (w : ℝ)
    (chart : KV 4 → Chart) : Prop where
  ratio : LiftsOn (fun u => (chart u).ratio) (centers b w)
  coord : LiftsOn (fun p => (chart p.1).coord p.2) (centers b w ×ˢ disc w 0)
  fair : ∀ u ∈ centers b w, Fair b w u (chart u)
  pass : ∀ u ∈ centers b w, Pass tests b lam mz w (chart u)

/--
* `lam` physical cosmological term
* `mz` axial frequency spacing in computational longitude
* `w` price allowance (also sets the depth band and local disc)
-/
def Ready (tests : List Test) (b : Ann K) (lam mz : K) (w : ℝ) : Prop :=
  ∃ chart, Family tests b lam mz w chart

/-! ## Weakening the requirement -/

variable {b : Ann K} {w w' : ℝ}

theorem centers_anti (h : w ≤ w') : centers b w' ⊆ centers b w := by
  rintro _ ⟨h0, h1, hx, hy⟩
  exact ⟨h0, h1, hx.mono h, hy⟩

variable {tests : List Test} {lam mz : K}

theorem Fair.mono {u : KV 4} {c : Chart} (hc : Fair b w u c) (h : w ≤ w') :
    Fair b w' u c :=
  { hc with
    hol := fun _ ha hd => hc.hol ha (hd.mono_right (disc_anti h))
    size y hy := hc.size y (disc_anti h hy)
    slide_eq hy hs := hc.slide_eq (disc_anti h hy) (disc_anti h hs) }

theorem Pass.mono {c : Chart} (hc : Pass tests b lam mz w c) (h : w ≤ w') :
    Pass tests b lam mz w' c :=
  ⟨fun t ht n hn hz => (hc.low t ht n hn hz).mono h⟩

theorem Family.mono {chart : KV 4 → Chart} (F : Family tests b lam mz w chart) (h : w ≤ w') :
    Family tests b lam mz w' chart where
  ratio := F.ratio.mono (centers_anti h)
  coord := F.coord.mono (Set.prod_mono (centers_anti h) (disc_anti h))
  fair u hu := (F.fair u (centers_anti h hu)).mono h
  pass u hu := (F.pass u (centers_anti h hu)).mono h

theorem Ready.mono (hR : Ready tests b lam mz w) (h : w ≤ w') :
    Ready tests b lam mz w' := by
  obtain ⟨c, hc⟩ := hR
  exact ⟨c, hc.mono h⟩

end
end

end OAI.MathematicalPhysics.VacuumCollapse.SmoothBranching.ADS.Ext.D.E.Touch
