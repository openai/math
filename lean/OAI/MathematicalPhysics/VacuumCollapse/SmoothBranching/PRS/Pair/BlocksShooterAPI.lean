module

public import OAI.MathematicalPhysics.VacuumCollapse.SmoothBranching.PRS.Pair.BlocksShooterPair
public import Mathlib.Analysis.SpecialFunctions.Pow.Complex

/-!
# Analytic arcs and staircase construction: interface

PRS I.B and I.C, SB Ra and Rb. For spectral testing we use
one-parameter arcs on which a primary varies from vacuum analytically.
This is made precise here, including the through-horizon two-power
expansion needed for continuation with respect to the temporal frequency.

* `Pair.Arc`: arc in the space of pairs, with analyticity of one side.
* `Pair.Spectrum`: genericity requirement on a spectral test.
* `Pair.Shooting` constructs a staircase given a test with genericity.
-/

namespace OAI.MathematicalPhysics.VacuumCollapse.SmoothBranching.PRS.Pair

set_option autoImplicit false
set_option genSizeOf false
set_option genInjectivity false

@[expose] public section

noncomputable section

open Set Filter Topology

namespace Arc

/-!
At any amplitude in the arc there is a disk where the coefficients
of the primary have holomorphic extensions (`extension` data). These use
the potential `x=-q` as radial variable, not just to fix the horizon at 0
but also to avoid evaluating a smooth turn density at complex arguments.

In addition there is a collar `0 < x < ε` of the horizon in which the
coefficients are given by exact convergent expansions. Put
`T=x^.01`, `U=x^(b−.99)` (with `b` the reciprocal rate, extended in
amplitude). We obtain holomorphic dependence in `(a,T,U)` with simple
prefactors specified below.
-/

abbrev Coord := ℂ × ℂ × ℂ

def polydisk (A : Set ℂ) (ρ : ℝ) : Set Coord :=
  A ×ˢ Metric.ball 0 ρ ×ˢ Metric.ball 0 ρ

def coord (b : ℂ → ℂ) (a : ℂ) (x : ℝ) : Coord :=
  (a,(x : ℂ)^ (0.01:ℂ),(x : ℂ) ^ (b a-0.99))

/-- A scalar field holomorphic on the disk and jointly continuous for all
positive potentials. -/
structure Hol (A : Set ℂ) (F : ℂ → ℝ → ℂ) : Prop where
  diff : ∀ x, 0 < x → ∀ a ∈ A, DifferentiableAt ℂ (fun s => F s x) a
  cont : ∀ x, 0 < x → ∀ a ∈ A, ContinuousAt (Function.uncurry F) (a,x)

/-- With an additional real argument `z`. -/
structure HolZ (A : Set ℂ) (F : ℂ → ℝ → ℝ → ℂ) : Prop where
  diff : ∀ x, 0 < x → ∀ z, ∀ a ∈ A, DifferentiableAt ℂ (fun s => F s x z) a
  cont : ∀ x, 0 < x → ∀ z, ∀ a ∈ A,
    ContinuousAt (fun p : ℂ × ℝ × ℝ => F p.1 p.2.1 p.2.2) (a,x,z)

/-- A collar field holomorphic on the polydisk, with an energy argument. -/
structure HolE (D : Set Coord) (F : Coord → ℝ → ℂ) : Prop where
  diff : ∀ e ∈ Ioo 1.5 2, ∀ a ∈ D, DifferentiableAt ℂ (fun s => F s e) a
  cont : ∀ e ∈ Ioo 1.5 2, ∀ a ∈ D, ContinuousAt (Function.uncurry F) (a,e)
  support : ∀ e ∈ Ioo 1.5 2, e ∉ Ioo 1.7 1.8 → ∀ a ∈ D, F a e = 0

/-- Collar coefficients. -/
structure Collar where
  -- metric
  y : Coord → ℂ
  kReg : Coord → ℂ
  R : Coord → ℂ
  l : Coord → ℂ
  dk : Coord → ℂ
  dl : Coord → ℂ
  dlTail : Coord → ℂ
  -- gas
  tr : Coord → ℝ → ℂ
  trY : Coord → ℝ → ℂ
  trZ : Coord → ℝ → ℂ
  tail : Coord → ℝ → ℂ
  tailY : Coord → ℝ → ℂ
  tailZ : Coord → ℝ → ℂ

/-- Extension data. `dk` and `dl` extend the ordinary `y` derivatives.
`zfz` stores **`z` times** the `z` derivative. -/
structure Ext where
  b : ℂ → ℂ
  y : ℂ → ℝ → ℂ
  k : ℂ → ℝ → ℂ
  R : ℂ → ℝ → ℂ
  l : ℂ → ℝ → ℂ
  dk : ℂ → ℝ → ℂ
  dl : ℂ → ℝ → ℂ
  f : ℂ → ℝ → ℝ → ℂ
  fy : ℂ → ℝ → ℝ → ℂ
  zfz : ℂ → ℝ → ℝ → ℂ
  collar : Collar

structure Collar.Good (C : Collar) (D : Set Coord) : Prop where
  y : ∀ a ∈ D, DifferentiableAt ℂ C.y a
  kReg : ∀ a ∈ D, DifferentiableAt ℂ C.kReg a
  R : ∀ a ∈ D, DifferentiableAt ℂ C.R a
  R_ne : ∀ a ∈ D, C.R a ≠ 0
  l : ∀ a ∈ D, DifferentiableAt ℂ C.l a
  dk : ∀ a ∈ D, DifferentiableAt ℂ C.dk a
  dl : ∀ a ∈ D, DifferentiableAt ℂ C.dl a
  dlTail : ∀ a ∈ D, DifferentiableAt ℂ C.dlTail a
  tr : HolE D C.tr
  trY : HolE D C.trY
  trZ : HolE D C.trZ
  tail : HolE D C.tail
  tailY : HolE D C.tailY
  tailZ : HolE D C.tailZ

namespace Ext

variable (E : Ext)

structure Realizes (i : Bool) (p : Pair) (a : ℝ) : Prop where
  b : E.b a = p.b i
  y : ∀ x, 0 < x → E.y a x = p.yOf i x
  k : ∀ x, 0 < x → E.k a x = (p.rad i).k (p.yOf i x)
  R : ∀ x, 0 < x → E.R a x = (p.rad i).R (p.yOf i x)
  l : ∀ x, 0 < x → E.l a x = (p.rad i).l (p.yOf i x)
  dk : ∀ x, 0 < x → E.dk a x = deriv (p.rad i).k (p.yOf i x)
  dl : ∀ x, 0 < x → E.dl a x = deriv (p.rad i).l (p.yOf i x)
  f : ∀ x, 0 < x → ∀ z, E.f a x z = (p.rad i).f (p.yOf i x) z
  fy : ∀ x, 0 < x → ∀ z, E.fy a x z = Pair.fy (p.rad i) (p.yOf i x) z
  zfz : ∀ x, 0 < x → ∀ z, E.zfz a x z = ↑(z * fz (p.rad i) (p.yOf i x) z)

structure Expansion (a : ℂ) (x : ℝ) : Prop where
  y : E.y a x = E.collar.y (coord E.b a x)
  k : E.k a x = -(E.b a)⁻¹ + x * E.collar.kReg (coord E.b a x)
  R : E.R a x = E.collar.R (coord E.b a x)
  l : E.l a x = E.collar.l (coord E.b a x)
  dk : E.dk a x = E.collar.dk (coord E.b a x)
  dl : E.dl a x = E.collar.dl (coord E.b a x) +
    (x : ℂ) ^ (2 * E.b a - 2) * E.collar.dlTail (coord E.b a x)
  tr : ∀ e ∈ Ioo 1.5 2, E.f a x (zTr (-x) e) = E.collar.tr (coord E.b a x) e
  trY : ∀ e ∈ Ioo 1.5 2, E.fy a x (zTr (-x) e) = E.collar.trY (coord E.b a x) e
  trZ : ∀ e ∈ Ioo 1.5 2, E.zfz a x (zTr (-x) e) = E.collar.trZ (coord E.b a x) e
  tail : ∀ e ∈ Ioo 1.5 2,
    E.f a x (zTail (-x) e) = (x : ℂ) ^ (E.b a) * E.collar.tail (coord E.b a x) e
  tailY : ∀ e ∈ Ioo 1.5 2,
    E.fy a x (zTail (-x) e) = (x : ℂ) ^ (E.b a - 1) * E.collar.tailY (coord E.b a x) e
  tailZ : ∀ e ∈ Ioo 1.5 2,
    E.zfz a x (zTail (-x) e) = (x : ℂ) ^ (E.b a) * E.collar.tailZ (coord E.b a x) e

structure Good (A : Set ℂ) (ρ ε : ℝ) : Prop where
  b : ∀ a ∈ A, DifferentiableAt ℂ E.b a
  b_lo : ∀ a ∈ A, 0.995 < (E.b a).re
  y : Hol A E.y
  k : Hol A E.k
  k_ne : ∀ a ∈ A, ∀ x, 0 < x → E.k a x ≠ 0
  R : Hol A E.R
  R_ne : ∀ a ∈ A, ∀ x, 0 < x → E.R a x ≠ 0
  l : Hol A E.l
  dk : Hol A E.dk
  dl : Hol A E.dl
  f : HolZ A E.f
  fy : HolZ A E.fy
  zfz : HolZ A E.zfz
  support : ∀ a ∈ A, ∀ x, 0 < x → ∀ z, ¬ (0 < z ∧ Sphere.Radial.energy (-x) z ∈ Ioo 1.7 1.8) →
    E.f a x z = 0 ∧ E.fy a x z = 0 ∧ E.zfz a x z = 0
  collar : E.collar.Good (polydisk A ρ)
  mem : ∀ a ∈ A, ∀ x ∈ Ioo 0 ε, coord E.b a x ∈ polydisk A ρ
  expand : ∀ a ∈ A, ∀ x ∈ Ioo 0 ε, E.Expansion a x

end Ext

end Arc

/-- An arc from vacuum, analytic on the indicated primary `i`. -/
structure Arc (G : ℝ → Pair) (i : Bool) (L : ℝ) : Prop where
  pos : 0 < L
  valid : ∀ a ∈ Icc 0 L, (G a).Valid
  smooth : ∀ a ∈ Icc 0 L, SmoothAt G a
  live : ∀ a ∈ Icc 0 L, (G a).Live ↔ 0 < a
  band : ∀ a ∈ Icc 0 L, (G a).ehi i = (G 0).ehi i
  near : ∀ a ∈ Icc 0 L, ∀ᶠ t in 𝓝 a, (G t).Valid ∧ SmoothAt G t
  extension : ∀ a₀ ∈ Icc 0 L,
    ∃ r > 0, ∃ ρ > 0, ∃ ε > 0, ∃ E : Arc.Ext,
      E.Good (Metric.ball a₀ r) ρ ε ∧
      ∀ (a : ℝ), (a : ℂ) ∈ Metric.ball (a₀ : ℂ) r → E.Realizes i (G a) a

/-- Spectral genericity on an arc (compare PRS I.C.5 and I.C.7).
`vacuum` concerns all right-half-plane frequencies at amplitude zero.
`axis` gives genericity uniformly in all imaginary-axis frequencies,
at the cost of finitely many amplitudes (per cutoff).
`horizontal` and `vertical` let us arrange disjoint failures also in the
right half-plane. -/
structure Arc.Generic (test : Test) (G : ℝ → Pair) (i : Bool) (L : ℝ) : Prop where
  vacuum : ∀ (m : ℕ) (z : ℂ), 0 ≤ z.re → test ((G 0).half i) m z
  axis : ∀ m,
    {a ∈ Icc 0 L | ∃ z : ℂ, z.re = 0 ∧ ¬ test ((G a).half i) m z}.Finite
  horizontal : ∀ (m : ℕ) (z : ℂ), 0 ≤ z.re →
    {a ∈ Icc 0 L | ¬ test ((G a).half i) m z}.Countable
  vertical : ∀ (m : ℕ), ∀ a ∈ Icc 0 L,
    {z : ℂ | 0 ≤ z.re ∧ ¬ test ((G a).half i) m z}.Countable

def Spectrum (test : Test) : Prop :=
  ∀ (G : ℝ → Pair) (i : Bool) (L : ℝ), Arc G i L → Arc.Generic test G i L

/-- Existence of the staircase. -/
class Shooting : Prop where
  exists_stair : ∀ test, Spectrum test → ∃ G, Stair test G

end
end

end OAI.MathematicalPhysics.VacuumCollapse.SmoothBranching.PRS.Pair
