module

public import OAI.MathematicalPhysics.VacuumCollapse.SmoothBranching.Sphere.Shot

/-!
# Spherically symmetric pairs

PRS I.B and SB Ra. Radial interface to a continuously self-similar
solution with **two regular centers**. Each side has the normalization of
`Sphere.Radial` (cf. also the simple/double exterior-horizon shots of Xb);
the two charts overlap on a spacelike-level bridge between similarity
horizons. Neither chart is required to go through the *other* horizon.

* `Pair`: data (including marks).
* `Pair.Valid`: radial solution and identities for both sides, matching,
  geometry, regularity including at each chart's own horizon.
* `Pair.SmoothAt`: regularity in a family.

Overall the low regularity cases are needed (in particular for the
construction of the caps). At sufficiently small rates there is high
regularity; away from the horizons there is no loss at all.
-/

namespace OAI.MathematicalPhysics.VacuumCollapse.SmoothBranching.PRS

set_option autoImplicit false
set_option genSizeOf false
set_option genInjectivity false

@[expose] public section

noncomputable section

open Set Filter Topology
open scoped ContDiff FastInstances

open Sphere

/-- Pair data in center-normalized EF gauges. Side `i` chart has coordinates
`(s,y)`, retarded time and radial coordinate, extending from its center
(`y = −∞`) up to the opposite horizon (`y < Y − c (!i)`). When going
from side `i` to side `!i`, reverse time orientation, reflect `y` in `Y/2`,
and subtract `w i y` from `s`. -/
structure Pair where
  rad : Bool → Radial
  /-- Horizon -/
  c : Bool → ℝ
  /-- Launch level (seam) -/
  m : Bool → ℝ
  /-- Energy band upper bound -/
  ehi : Bool → ℝ
  /-- Overlap clock offset -/
  w : Bool → ℝ → ℝ

namespace Pair

variable (p : Pair) (i : Bool)

def Y : ℝ := p.m false + p.m true

def Band : Set ℝ := Ioo (Real.sqrt 3) (p.ehi i)

/-- Horizon rate (the negative radial derivative of `−q`). -/
def κ : ℝ := -(p.rad i).k (p.c i)

/-- Reciprocal rate. -/
def b : ℝ := (p.κ i)⁻¹

/-- Gas case, as opposed to vacuum. -/
def Live : Prop := p.κ false < 1

/-- Smallness test for high-order regularity at side `i`. -/
def Small (n : ℕ) : Prop := 100 * ((n : ℝ) + 1) < p.b i

/-- Overlap matching at a point. -/
structure Match (y : ℝ) : Prop where
  q : (p.rad (!i)).q (p.Y-y) = (p.rad i).q y
  k : (p.rad (!i)).k (p.Y-y) = -(p.rad i).k y
  R : (p.rad (!i)).R (p.Y-y) = Real.exp (p.w i y) * (p.rad i).R y
  l : (p.rad (!i)).l (p.Y-y) = (p.rad i).P y / (p.rad i).q y
  f : ∀ z, 0 < z →
    (p.rad (!i)).f (p.Y-y) (2 * (p.rad i).q y / z) =
      Real.exp (-p.w i y) * (p.rad i).f y z
  dw : HasDerivAt (p.w i) (1 / (p.rad i).q y) y
  rev : p.w (!i) (p.Y-y) = -p.w i y

/-! ### Energy packets near the horizon

Real packet estimates at either horizon, using absolute energy `e`.
Two branches: the transverse and the tail packet. In particular
we give quantitative decay for the tail including first derivatives
of the gas root in a cone formula useful for the linearized equations.
-/

def fy (g : Radial) (y z : ℝ) : ℝ :=
  fderiv ℝ (Function.uncurry g.f) (y,z) (1,0)

def fz (g : Radial) (y z : ℝ) : ℝ :=
  fderiv ℝ (Function.uncurry g.f) (y,z) (0,1)

/-- Transverse packet's `z` coordinate. -/
def zTr (q e : ℝ) : ℝ := e + Real.sqrt (e^2 + 2*q)

/-- Tail packet's `z` coordinate (`q ≠ 0`). -/
def zTail (q e : ℝ) : ℝ := |e - Real.sqrt (e^2 + 2*q)|

/-- One-sided tail packet divided by a power of `|q|`. -/
def tailPart (g : Radial) (F : ℝ → ℝ → ℝ) (σ : ℝ) (j : ℕ) (y e : ℝ) : ℝ :=
  if 0 < σ * g.q y then F y (zTail (g.q y) e) / |g.q y| ^ j else 0

/-- Tail estimates away from the empty energy range, including through
the closed edges of the actual band of energies. -/
structure Tail : Prop where
  bound : ∃ B, ∀ᶠ y in 𝓝 (p.c i), (p.rad i).q y ≠ 0 → ∀ e ∈ Icc 1.6 1.9,
    let g := p.rad i
    let z := zTail (g.q y) e
    |g.f y z| ≤ B * |g.q y| ^ p.b i ∧
    |fy g y z| ≤ B * |g.q y| ^ (p.b i - 1) ∧
    |z * fz g y z| ≤ B * |g.q y| ^ p.b i
  smooth : ∀ (σ : ℝ) (j n : ℕ), (j : ℝ) + n + 1 < p.b i → ∀ e ∈ Icc 1.6 1.9,
    let g := p.rad i
    ContDiffAt ℝ n (Function.uncurry (tailPart g g.f σ j)) (p.c i,e) ∧
    ContDiffAt ℝ n (Function.uncurry (tailPart g (fy g) σ j)) (p.c i,e) ∧
    ContDiffAt ℝ n (Function.uncurry (tailPart g (fun y z => z * fz g y z) σ j)) (p.c i,e)

/-- On this part of the chart (`y` coordinates), potential `x = −q` is
itself a good coordinate with inverse `yOf`. It includes the primary and a
collar on the bridge. -/
def flank : Set ℝ :=
  {y | y < p.Y - p.c (!i) ∧ ∀ z ≤ y, (p.rad i).k z < 0}

def yOf : ℝ → ℝ :=
  Function.invFunOn (fun y => -(p.rad i).q y) (p.flank i)

/-- Transverse packet regularity in energy through a collar. Factor
through an auxiliary parameter `K y` (this can carry, besides the
potential, two one-sided tail powers). -/
def Transverse : Prop :=
  ∃ (K : ℝ → ℝ × ℝ × ℝ)
    (F : (ℝ × ℝ × ℝ) × ℝ → ℝ × ℝ × ℝ),
    ∀ᶠ y in 𝓝 (p.c i), ContinuousAt K y ∧
      ∀ e ∈ Ioo 1.5 2,
        let g := p.rad i
        let z := zTr (g.q y) e
        ContDiffAt ℝ ∞ F (K y,e) ∧ F (K y,e) = (g.f y z, fy g y z, z * fz g y z)

/-! ### Regularity -/

/-- Joint regularity in a path. -/
structure SmoothAt (G : ℝ → Pair) (t : ℝ) : Prop where
  c : ∀ i, ContDiffAt ℝ ∞ (fun s => (G s).c i) t
  κ : ∀ i, ContDiffAt ℝ ∞ (fun s => (G s).κ i) t
  m : ∀ i, ContDiffAt ℝ ∞ (fun s => (G s).m i) t
  ehi : ∀ i, ContDiffAt ℝ ∞ (fun s => (G s).ehi i) t
  w : ∀ i y, (G t).c i < y → y < (G t).Y - (G t).c (!i) →
    ContDiffAt ℝ ∞ (fun r : ℝ × ℝ => (G r.1).w i r.2) (t,y)
  low : ∀ (n : ℕ) i y, y < (G t).Y - (G t).c (!i) →
    Radial.LowAt n (fun s => (G s).rad i) t y
  D : ∀ i y, y < (G t).Y - (G t).c (!i) →
    ContinuousAt (fun r : ℝ × ℝ => ((G r.1).rad i).D r.2) (t,y)
  high : ∀ (n : ℕ) i y, (G t).Small i n → y < (G t).Y - (G t).c (!i) →
    Radial.RegularAt n (fun s => (G s).rad i) t y

/-- The divided difference `(k−k_horizon)/(−q)`, continued at the
horizon where the numerator vanishes. -/
def kReg (y : ℝ) : ℝ :=
  if y = p.c i then deriv (p.rad i).k y / (p.rad i).k y
  else ((p.rad i).k y - (p.rad i).k (p.c i)) / (-(p.rad i).q y)

/-- A paired solution. -/
structure Valid : Prop where
  frozen : ∀ i y, y < p.Y - p.c (!i) → (p.rad i).FrozenAt y
  dl : ∀ i y, y < p.Y - p.c (!i) →
    HasDerivAt (p.rad i).l ((p.rad i).l y ^ 2 - (p.rad i).D y) y
  core : ∀ i y, y ≤ -3.5 → (p.rad i).CoreAt y
  matching : ∀ i y, p.c i < y → y < p.Y - p.c (!i) → p.Match i y
  -- geometry
  c_lower : ∀ i, -3.5 < p.c i
  m_lower : ∀ i, p.c i + 0.5 < p.m i
  l_le : ∀ i, (p.rad i).l (p.c i) ≤ 0.5
  κ_pos : ∀ i, 0 < p.κ i
  κ_le : ∀ i, p.κ i ≤ 1
  k_neg : ∀ i y, y ≤ p.c i → (p.rad i).k y < 0
  q_neg : ∀ i y, y < p.c i → (p.rad i).q y < 0
  q_c : ∀ i, (p.rad i).q (p.c i) = 0
  q_pos : ∀ i y, p.c i < y → y < p.Y - p.c (!i) → 0 < (p.rad i).q y
  q_bound : ∀ i y, -6 ≤ y → y < p.Y - p.c (!i) → (p.rad i).q y ∈ Ioo (-20) 20
  q_near : ∀ i y, p.c i - 0.05 ≤ y → y < p.Y - p.c (!i) → -1 < (p.rad i).q y
  -- energy bands occupied exactly in the nonvacuum case
  ehi_bounds : ∀ i, p.ehi i ∈ Ioo (Real.sqrt 3) 1.733
  live : ∀ i, p.Live ↔ p.κ i < 1
  gas : ∀ i y, y < p.Y - p.c (!i) → ∀ z, 0 < z →
    let e := Radial.energy ((p.rad i).q y) z
    0 < (p.rad i).f y z ↔ p.Live ∧ (e ∈ p.Band i ∨ -e ∈ p.Band (!i))
  vacuum : ¬p.Live → ∀ i,
    p.c i = -2 ∧ p.m i = -1 ∧ ∀ y, y < p.Y - p.c (!i) → (p.rad i).CoreAt y
  -- regularity
  smooth : SmoothAt (fun _ => p) 0
  k_two : ∀ i y, y < p.Y - p.c (!i) → ContDiffAt ℝ 2 (p.rad i).k y
  f_two : ∀ i y, y < p.Y - p.c (!i) → ∀ z, 0 < z →
    ContDiffAt ℝ 2 (Function.uncurry (p.rad i).f) (y,z)
  kReg : ∀ i n, n = 0 ∨ p.Small i n → ContDiffAt ℝ n (p.kReg i) (p.c i)
  tail : ∀ i, p.Tail i
  transverse : ∀ i, p.Transverse i

/-! ### Interior restriction

Record just the primary data. This keeps the test for spectral properties
independent of the bridge and the other side. In `Pair.half i` the radial
functions are arbitrarily (but consistently) filled out by zero past the
horizon `c`; their regularity and radial derivatives at `c` are to be taken
from within or using the original pair. -/

structure Half where
  rad : Radial
  c : ℝ
  ehi : ℝ

def half : Pair.Half where
  rad := {
    q y := if y ≤ p.c i then (p.rad i).q y else 0
    k y := if y ≤ p.c i then (p.rad i).k y else 0
    R y := if y ≤ p.c i then (p.rad i).R y else 0
    l y := if y ≤ p.c i then (p.rad i).l y else 0
    f y := if y ≤ p.c i then (p.rad i).f y else 0
  }
  c := p.c i
  ehi := p.ehi i

/-- Predicate at an angular cutoff and a temporal frequency. -/
abbrev Test := Pair.Half → ℕ → ℂ → Prop

/-! ### Staircase -/

def AxisPass (test : Test) (p : Pair) (i : Bool) : Prop :=
  ∀ (m : ℕ) (z : ℂ), z.re = 0 → test (p.half i) m z

/-- Both sides work on the axis; for each frequency in the right
half-plane at least one side works (the same for all cutoffs). -/
structure Distinguished (test : Test) (p : Pair) : Prop where
  axis : ∀ i, p.AxisPass test i
  right : ∀ z : ℂ, 0 ≤ z.re → ∃ i, ∀ m, test (p.half i) m z

/-- A path towards arbitrarily small rates, with mode testing. -/
structure Stair (test : Test) (G : ℝ → Pair) : Prop where
  valid : ∀ t, (G t).Valid
  smooth : ∀ t, SmoothAt G t
  early : ∀ t ≤ 0, G t = G 0
  live : ∀ t, (G t).Live ↔ 0 < t
  spread : ∀ t, |(G t).b false - (G t).b true| < 0.001
  /-- Each strict ordering of the two rates occurs arbitrarily late. -/
  alternate : ∀ i a, ∃ t ≥ a, (G t).b i < (G t).b (!i)
  slow : ∀ i, Tendsto (fun t => (G t).b i) atTop atTop
  long : ∀ i, Tendsto (fun t => (G t).c i) atTop atTop
  start : ∀ (i : Bool) (m : ℕ) (z : ℂ), 0 ≤ z.re → test ((G 0).half i) m z
  radial : ∀ t, ∃ i, ∀ z : ℂ, z.re = 0 → test ((G t).half i) 0 z
  late : ∀ᶠ t in atTop, ∃ i, (G t).AxisPass test i ∧ ∀ n : ℕ, 2 * (G t).b i ≠ n
  distinguished : ∀ a, ∃ t ≥ a, (G t).Distinguished test

end Pair

end
end

end OAI.MathematicalPhysics.VacuumCollapse.SmoothBranching.PRS
