module

public import OAI.MathematicalPhysics.VacuumCollapse.SmoothBranching.ADS.ZoomCalc.ExteriorBaseComplex
public import Mathlib.LinearAlgebra.Matrix.NonsingularInverse

/-!
# Jets for the aperture optics

See ADS `dann` (optical steering by the pole trick), F.D7.
Here is vocabulary for both **what** to steer, and the
jet space targeted. Work over K.

In the axial reduction, we want control of the averaged characteristic
cone (on a selected patch). Use a null frame for the background,
fix the first momentum component to 1, use scaled transverse components
`r`, `s`, and solve for the remaining component. In this patch we will
want to compare Hamiltonians based on the cone, and only need some
precision. We take a Picard approximate root and extract *finite*
angular jets. This will suffice because of a price gain when going to
the physical angles of interest.

For convenience everything is polynomial in samples on a small grid
(for instance, we can take this into an auxiliary parameter space and
have trivial statements of regularity, no root branches in the definitions).
We interpolate at high degree and only need a much shorter jet.

This file defines the operations, including the weights for use with the
normalized variable (divide it by node spacing), and sets up
jargon for the estimates.
-/

namespace OAI.MathematicalPhysics.VacuumCollapse.SmoothBranching.ADS.Ext.D.E.Ark

set_option autoImplicit false
set_option genSizeOf false
set_option genInjectivity false

@[expose] public section

noncomputable section

open ZoomCalc Matrix

/-- Bivariate jet slots through degree n. -/
abbrev Spot (n : ℕ) :=
  {p : Fin (n+1) × Fin (n+1) // (p.1 : ℕ) + (p.2 : ℕ) ≤ n}

abbrev Spot.i {n : ℕ} (p : Spot n) := (p.val.1 : ℕ)
abbrev Spot.j {n : ℕ} (p : Spot n) := (p.val.2 : ℕ)

variable [Zoom]

abbrev Momentum := Fin 4 → K
abbrev Square := Momentum → KC

/-- Sampling parameters. -/
structure Grid where
  /-- Number of nodes. -/
  d : ℕ
  /-- Spacing. -/
  shrink : K

namespace Grid
variable (g : Grid)

abbrev Index := Fin g.d

/-- Nodes xᵢ. -/
def node (i : g.Index) : K := g.shrink * (i : ℕ)

/-- Inverse Vandermonde for unit spacing. -/
def matrix : Matrix g.Index g.Index ℝ :=
  (Matrix.of (fun i j => ((i : ℕ) : ℝ) ^ (j : ℕ)))⁻¹

/-- Interpolation weights for unit spacing. -/
def unscaled (n : ℕ) (i : g.Index) : K :=
  if h : n < g.d then K.real (g.matrix ⟨n,h⟩ i) else 0

/-- Weights extracting coefficient n. -/
def weight (n : ℕ) (i : g.Index) : K :=
  g.unscaled n i / g.shrink ^ n

/-- Coefficient sampler. -/
def sample (f : K → KC) (n : ℕ) : KC :=
  ∑ i, g.weight n i • f (g.node i)

/-- Full interpolant, evaluated with possibly complex argument. -/
def interp (f : K → KC) (x : KC) : KC :=
  ∑ n ∈ Finset.range g.d, x ^ n * g.sample f n

/-- Bivariate sampler. -/
def double (f : K → K → KC) (n m : ℕ) : KC :=
  g.sample (fun r => g.sample (f r) m) n

/-- Bivariate sampler through degree n. -/
def jet (n : ℕ) (f : K → K → KC) (p : Spot n) : KC :=
  g.double f p.i p.j

/-- Picard. -/
@[no_expose] def iterate (n : ℕ) (f : K → KC) : KC :=
  (g.interp f)^[n] 0

theorem iterate_zero (f : K → KC) : g.iterate 0 f = 0 := by rw [iterate]; rfl

theorem iterate_succ (f : K → KC) (n : ℕ) :
    g.iterate (n+1) f = g.interp f (g.iterate n f) := by
  rw [iterate, Function.iterate_succ_apply', iterate]

end Grid

/-- Aperture parameters. -/
structure Bow where
  grid : Grid
  pi : K
  /-- Columns: null pair, then screen. -/
  axes : Matrix (Fin 4) (Fin 4) K

namespace Bow
variable (b : Bow)

/-- Momentum with the indicated frame components. -/
def draw (r s z : K) : Momentum :=
  b.axesᵀ⁻¹ *ᵥ ![1, ((r^2 + s^2)/2 + z)/b.pi^2, r/b.pi, s/b.pi]

/-- Pull the Hamiltonian (momentum-square convention) into the
grid, scaling and subtracting what would come from the background.
Here `z` is the deviation of a scaled frame component from the
background cone. -/
def pull (A : Square) (r s z : K) : KC :=
  (z : KC) + (b.pi^2 / 2) • A (b.draw r s z)

/-- Picard root at transverse components r, s. This returns just the z component. -/
def root (A : Square) (r s : K) : KC :=
  b.grid.iterate b.grid.d (b.pull A r s)

/-- Jet through degree n. -/
def jet (n : ℕ) (A : Square) : Spot n → KC :=
  b.grid.jet n (b.root A)

end Bow

/-- Width in slit variables on which `pull` is regularly small. -/
structure Bow.Slit (b : Bow) (A : Square) (w a : ℝ) : Prop where
  hol : Hol (fun x => b.pull A x.1 x.2.1 x.2.2)
    ({r | High w r} ×ˢ ({s | High w s} ×ˢ {z | High w z}))
  price (r s z : K) :
    High w r → High w s → High w z → Price a (b.pull A r s z)

/-- Reality on the slit. -/
def Bow.Real (b : Bow) (A : Square) (w : ℝ) : Prop :=
  ∀ r s z : K, High w r → High w s → High w z →
    (b.pull A r s z).im = 0

/-- Mild assumptions for the grid. -/
structure Grid.Valid (g : Grid) (μ : ℝ) : Prop where
  num : 0 < g.d
  spacing : ExactPrice μ g.shrink
  nonneg : 0 ≤ μ

/-! ## Elementary algebra and estimates

`Grid.Law` records some properties not requiring any regularity of
the input data. In particular we can cheaply estimate the Picard
root: say all samples used cost at least `a`, i.e. have price ≥ `a`,
where `a` is much bigger than price `μ` of the spacing. Then the root
is (f(0)) plus an error at cost (2a-μ).

`Grid.Analysis` records what happens with analytic data. It is convenient
that for the bivariate sampler, in a price hypothesis used to reconstruct
up to some error, it suffices to sample through some total degree n
(vs a box of degrees). We can use this fact on the difference of two
Picard roots.
-/

structure Grid.Law (g : Grid) (μ : ℝ) : Prop where
  price_node (i) : Price μ (g.node i)
  price_unscaled (n i) : Price 0 (g.unscaled n i)
  price_weight (n : ℕ) (i) : Price (-(n * μ)) (g.weight n i)
  moment (n) {k : ℕ} (hk : k < g.d) :
    ∑ i, g.weight n i * (g.node i) ^ k = if n = k then 1 else 0
  price_sample {f : K → KC} {a : ℝ} (h : ∀ i, Price a (f (g.node i))) (n : ℕ) :
    Price (a - n * μ) (g.sample f n)
  price_double {f : K → K → KC} {a : ℝ}
      (h : ∀ i j, Price a (f (g.node i) (g.node j))) (n m : ℕ) :
    Price (a - (n + m) * μ) (g.double f n m)
  price_jet {f : K → K → KC} {a : ℝ}
      (h : ∀ i j, Price a (f (g.node i) (g.node j))) (n : ℕ) :
    Price (a - n * μ) (g.jet n f)
  sample_zero (f) : g.sample f 0 = f 0
  interp_zero (f) : g.interp f 0 = f 0
  interp_node (f i) : g.interp f (g.node i) = f (g.node i)
  price_interp {f : K → KC} {a : ℝ}
      (h : ∀ i, Price a (f (g.node i))) {x : KC} (hx : Price μ x) :
    Price a (g.interp f x)
  price_iterate {f : K → KC} {a : ℝ}
      (ha : μ ≤ a) (h : ∀ i, Price a (f (g.node i))) (l) :
    Price a (g.iterate l f)
  price_iterate_sub {f f' : K → KC} {a q : ℝ}
      (ha : μ ≤ a) (h : ∀ i, Price a (f (g.node i)))
      (h' : ∀ i, Price a (f' (g.node i)))
      (hd : ∀ i, Price q (f (g.node i) - f' (g.node i))) (l) :
    Price q (g.iterate l f - g.iterate l f')
  linear_iterate {f f' : K → KC} {a q : ℝ}
      (ha : μ ≤ a) (h : ∀ i, Price a (f (g.node i)))
      (h' : ∀ i, Price a (f' (g.node i)))
      (hd : ∀ i, Price q (f (g.node i) - f' (g.node i))) {l : ℕ} (hl : 0 < l) :
    Price (q + a - μ) (g.iterate l f - g.iterate l f' - (f 0 - f' 0))
  arc_iterate {f : K → K → KC} (h : ∀ i, Arc (fun t => f t (g.node i))) (l) :
    Arc (fun t => g.iterate l (f t))

structure Grid.Analysis (g : Grid) (μ : ℝ) : Prop where
  sharp_sample {f : K → KC} {a w : ℝ} (hw : w < μ)
      (h : Hol f {z | High w z}) (hp : ∀ z, High w z → Price a (f z)) (n : ℕ) :
    Price (a - n * w) (g.sample f n)
  error_interp {f : K → KC} {a w : ℝ} (hw : w < μ)
      (h : Hol f {z | High w z}) (hp : ∀ z, High w z → Price a (f z))
      {x : K} (hx : Price μ x) :
    Price (a + g.d * (μ - w)) (f x - g.interp f x)
  sharp_double {f : K → K → KC} {a w : ℝ} (hw : w < μ)
      (h : Hol (fun x => f x.1 x.2) ({r | High w r} ×ˢ {s | High w s}))
      (hp : ∀ r s, High w r → High w s → Price a (f r s)) (n m : ℕ) :
    Price (a - (n + m) * w) (g.double f n m)
  recover {f : K → K → KC} {a w q ρ : ℝ} {n : ℕ} (hw : w < μ)
      (h : Hol (fun x => f x.1 x.2) ({r | High w r} ×ˢ {s | High w s}))
      (hp : ∀ r s, High w r → High w s → Price a (f r s))
      (hq : Price q (g.jet n f)) (hρ : μ ≤ ρ)
      {r s : K} (hr : Price ρ r) (hs : Price ρ s)
      (edge : q ≤ a + g.d * (μ - w)) (order : q ≤ a + (n + 1) * (ρ - w)) :
    Price q (f r s)

structure Bow.Analysis (b : Bow) (μ : ℝ) : Prop where
  hol_root {w a : ℝ} {A} (hw : w < μ) (h : b.Slit A w a) :
    Hol (fun x => b.root A x.1 x.2) ({r | High w r} ×ˢ {s | High w s})
  price_root {w a : ℝ} {A} (hw : w < μ) (ha : μ ≤ a)
      (h : b.Slit A w a)
      {r s : K} (hr : High w r) (hs : High w s) :
    Price a (b.root A r s)
  real_root {w : ℝ} {A} (hw : w < μ) (h : b.Real A w)
      {r s : K} (hr : High w r) (hs : High w s) :
    (b.root A r s).im = 0
  shell {w a : ℝ} {A} (hw : w < μ) (ha : μ ≤ a)
      (h : b.Slit A w a) (hA : b.Real A w)
      {r s : K} (hr : High w r) (hs : High w s) :
    Price (a + b.grid.d * (μ - w))
      ((b.pi^2 / 2) • A (b.draw r s (b.root A r s).re))
  recover {w a q ρ : ℝ} {n : ℕ} {A B} (hw : w < μ) (ha : μ ≤ a)
      (hA : b.Slit A w a) (hB : b.Slit B w a)
      (hq : Price q (b.jet n A - b.jet n B)) (hρ : μ ≤ ρ)
      {r s : K} (hr : Price ρ r) (hs : Price ρ s)
      (edge : q ≤ a + b.grid.d * (μ - w)) (order : q ≤ a + (n + 1) * (ρ - w)) :
    Price q (b.root A r s - b.root B r s)

class RootTheorem : Prop where
  grid_law [Zoom] {g : Grid} {μ : ℝ} : g.Valid μ → g.Law μ
  grid_analysis [Zoom] {g : Grid} {μ : ℝ} : g.Valid μ → g.Analysis μ
  bow_analysis [Zoom] (b : Bow) {μ : ℝ} : b.grid.Valid μ → b.Analysis μ

namespace Grid
variable (g : Grid)

theorem sample_sub (f f' : K → KC) (n) :
    g.sample (fun r => f r - f' r) n = g.sample f n - g.sample f' n := by
  simp only [sample, smul_sub, Finset.sum_sub_distrib]

theorem double_sub (f f' : K → K → KC) (n m) :
    g.double (fun r s => f r s - f' r s) n m = g.double f n m - g.double f' n m := by
  simp only [double, sample_sub]

theorem jet_sub (n) (f f' : K → K → KC) :
    g.jet n (fun r s => f r s - f' r s) = g.jet n f - g.jet n f' :=
  funext fun _ => g.double_sub _ _ _ _

variable [RootTheorem] {g} {μ : ℝ}

theorem Valid.law (hg : g.Valid μ) : g.Law μ :=
  RootTheorem.grid_law hg

theorem Valid.analysis (hg : g.Valid μ) : g.Analysis μ :=
  RootTheorem.grid_analysis hg

end Grid

namespace Bow

variable [RootTheorem] (b : Bow) {μ : ℝ}

theorem analysis (hg : b.grid.Valid μ) : b.Analysis μ :=
  RootTheorem.bow_analysis _ hg

variable {a q : ℝ} {A B : Square}

/-- Bounds on grid samples suffice for difference estimates,
including a linearization around small data. -/
theorem price_jet_pair (hg : b.grid.Valid μ) (ha : μ ≤ a)
    (hA : ∀ i j k, Price a (b.pull A (b.grid.node i) (b.grid.node j) (b.grid.node k)))
    (hB : ∀ i j k, Price a (b.pull B (b.grid.node i) (b.grid.node j) (b.grid.node k)))
    (hd : ∀ i j k, Price q (b.pull A (b.grid.node i) (b.grid.node j) (b.grid.node k) -
      b.pull B (b.grid.node i) (b.grid.node j) (b.grid.node k))) (n : ℕ) :
    Price (q - n * μ) (b.jet n A - b.jet n B) ∧
    Price (q + a - μ - n * μ)
      (b.jet n A - b.jet n B - b.grid.jet n (fun r s => b.pull A r s 0 - b.pull B r s 0)) := by
  have law := hg.law
  unfold jet
  rw [← Grid.jet_sub]
  constructor
  · exact law.price_jet (fun i j =>
      law.price_iterate_sub ha (hA i j) (hB i j) (hd i j) _) _
  rw [← Grid.jet_sub]
  exact law.price_jet (fun i j =>
    law.linear_iterate ha (hA i j) (hB i j) (hd i j) hg.num) _

end Bow

end
end

end OAI.MathematicalPhysics.VacuumCollapse.SmoothBranching.ADS.Ext.D.E.Ark
