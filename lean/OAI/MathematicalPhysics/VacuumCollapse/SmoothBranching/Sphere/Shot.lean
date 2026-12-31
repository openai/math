module

public import Mathlib.Analysis.Calculus.ContDiff.Comp
public import Mathlib.Analysis.SpecialFunctions.Exp
public import Mathlib.MeasureTheory.Integral.Bochner.Basic
public import Mathlib.MeasureTheory.Measure.Lebesgue.Basic
public import OAI.MathematicalPhysics.VacuumCollapse.SmoothBranching.FastInstances.FastInstances

/-!
# Spherical similarity profiles: radial construction, interface

SB Xb1 and Io1.2 (see also CLK S1/S2 and V C5).

`Shots.exists_work`: a family of spherical shots, through a double horizon at
each primary setting, and a path of simple profiles to each nearby split
shot. The `Shots` class is the contract for the radial construction only.
All gas is described at the level of a **square root** `Radial.f`. Besides
existence, we include geometric signs, the Einstein identities, energy bands
and joint smoothness (less in the large-rate part of the path).
-/

namespace OAI.MathematicalPhysics.VacuumCollapse.SmoothBranching.Sphere

set_option autoImplicit false

@[expose] public section

noncomputable section

open Set Filter Topology MeasureTheory
open scoped ContDiff FastInstances

/-! ## Radial charts -/

/-- Fields on a radial interval.

In either chart (call its coordinates `s,y` here), area radius is
`exp (-s) / R y`. The metric divided by area radius squared is
`2 q ds² - 2 ds dy + γ`, with `q = -V/2` in the CLK notation.
`k = -q'`, `l = -R'/R`.

Label a nonradial ray by a covector with angular momentum of length one;
take orientation of the chart and put `p_y = -1/z`. The square root of
physical brightness at this normalization is `exp(-s) * f(y,z) / √π`.
So `f² = F` in CLK S1. We set `f` to zero on `z ≤ 0`.
-/
structure Radial where
  q : ℝ → ℝ
  k : ℝ → ℝ
  R : ℝ → ℝ
  l : ℝ → ℝ
  f : ℝ → ℝ → ℝ

namespace Radial

/-- Signed energy `-p_s` for normalization as above (`z>0`). -/
def energy (q z : ℝ) : ℝ := (z^2 / 2 - q) / z

/-- Gas moments `μ_j` in CLK S1. Important: input is the **root**. -/
def moment (j : ℤ) (f : ℝ → ℝ) : ℝ :=
  ∫ z in Ioi (0:ℝ), f z ^ 2 * z ^ j / z

variable (g : Radial)

def P (y : ℝ) : ℝ := 1 - g.q y * g.l y

def A (y : ℝ) : ℝ := 2 * g.l y * g.P y

def D (y : ℝ) : ℝ := g.R y ^ 2 * moment (-2) (g.f y)

def C (y : ℝ) : ℝ := g.R y ^ 2 * moment 0 (g.f y)

def U (y : ℝ) : ℝ := g.R y ^ 2 * moment 2 (g.f y)

/-- Self-similar Einstein and square-root transport equations at a point,
with positivity and support. At low-regularity horizons we may lack
differentiability of `l`. -/
structure FrozenAt (y : ℝ) : Prop where
  l_pos : 0 < g.l y
  P_pos : 0 < g.P y
  R_pos : 0 < g.R y
  f_nonneg : ∀ z, 0 ≤ g.f y z
  support : ∀ z, g.f y z ≠ 0 → z ∈ Ioo 0 10000
  dq : HasDerivAt g.q (- g.k y) y
  dk : HasDerivAt g.k (-2 + 3 * g.A y + 3 * g.C y) y
  dR : HasDerivAt g.R (-g.l y * g.R y) y
  dP : HasDerivAt g.P ((1 - 2 * g.A y - g.C y) / 2) y
  dl_off : g.q y ≠ 0 → HasDerivAt g.l (g.l y ^ 2 - g.D y) y
  constraint :
    g.q y * ((1 - 2 * g.A y - g.C y) / 2) +
    g.k y * g.P y + g.P y ^ 2 - g.U y / 4 = 0
  df : ∀ z : ℝ, 0 < z → DifferentiableAt ℝ (Function.uncurry g.f) (y, z)
  transport : ∀ z : ℝ, 0 < z →
    fderiv ℝ (Function.uncurry g.f) (y,z) (z^2/2 + g.q y, -g.k y * z) = g.f y z

/-- Core Minkowski fields in first-chart normalization. -/
structure CoreAt (y : ℝ) : Prop where
  q : g.q y = -(y^2 + 2*y)/2
  k : g.k y = y + 1
  R : g.R y = -y
  l : g.l y = -1/y
  f : ∀ z, g.f y z = 0

variable {X : Type} [NormedAddCommGroup X] [NormedSpace ℝ X]

structure RegularAt (n : ℕ) (G : X → Radial) (p : X) (y : ℝ) : Prop where
  q : ContDiffAt ℝ n (fun r : X × ℝ => (G r.1).q r.2) (p,y)
  k : ContDiffAt ℝ n (fun r : X × ℝ => (G r.1).k r.2) (p,y)
  R : ContDiffAt ℝ n (fun r : X × ℝ => (G r.1).R r.2) (p,y)
  l : ContDiffAt ℝ n (fun r : X × ℝ => (G r.1).l r.2) (p,y)
  f : ∀ z, ContDiffAt ℝ n (fun r : X × ℝ × ℝ => (G r.1).f r.2.1 r.2.2) (p,y,z)
  rad : ∀ i ≤ n, ∀ u, ContDiffAt ℝ n
    (fun r : X × ℝ × ℝ => (G r.1).f r.2.1 (√r.2.2) / (√r.2.2) ^ i) (p,y,u)

/-- Large-rate version. Moments `D` are locally bounded even through
such horizons; the others are continuous. Also `|f| ≲ z`. -/
structure LowAt (n : ℕ) (G : X → Radial) (p : X) (y : ℝ) : Prop where
  q : ContinuousAt (fun r : X × ℝ => (G r.1).q r.2) (p,y)
  k : ContinuousAt (fun r : X × ℝ => (G r.1).k r.2) (p,y)
  R : ContinuousAt (fun r : X × ℝ => (G r.1).R r.2) (p,y)
  l : ContinuousAt (fun r : X × ℝ => (G r.1).l r.2) (p,y)
  f : ∀ z, ContinuousAt (fun r : X × ℝ × ℝ => (G r.1).f r.2.1 r.2.2) (p,y,z)
  f_bound : ∃ B, ∀ᶠ r : X × ℝ in 𝓝 (p,y), ∀ z : ℝ, 0 < z → |(G r.1).f r.2 z| ≤ B * z
  C : ContinuousAt (fun r : X × ℝ => (G r.1).C r.2) (p,y)
  U : ContinuousAt (fun r : X × ℝ => (G r.1).U r.2) (p,y)
  D : ∃ B, ∀ᶠ r : X × ℝ in 𝓝 (p,y), |(G r.1).D r.2| ≤ B
  regular : (G p).q y ≠ 0 → RegularAt n G p y

end Radial

/-! ## Two charts -/

/-- Profiles in two opposite charts through and beyond the second horizon,
or the corresponding region for positive minimum shots.

* I radial coordinate `y` ranges over `y < Y − h`, first horizon at `c`.
* E radial coordinate `x` ranges over `lo < x < Y − c`. We'll specify a
  lower bound `lo < h` in the assertions. In simple shots and at the double,
  first E horizon is `x = h`.
* Overlap: `c < y < Y − h`, or `h < x < Y − c`.
  Chart change `x = Y − y`, `s_E = s_I − w(y)`. (`x` corresponds to
  `ỹ + Y` in tilded coordinates.)
* Energy sets `prim`, `sec` are occupied primary and secondary bands,
  in **absolute** energy; can be empty in the path from flat space.
-/
structure Shot where
  I : Radial
  E : Radial
  c : ℝ
  Y : ℝ
  h : ℝ
  w : ℝ → ℝ
  prim : Set ℝ
  sec : Set ℝ

namespace Shot

open Radial

def κ (s : Shot) := -s.I.k s.c

def χ (s : Shot) := -s.E.k s.h

/-- Chart matching at a point of overlap. -/
structure Match (s : Shot) (y x : ℝ) : Prop where
  q : s.E.q x = s.I.q y
  k : s.E.k x = -s.I.k y
  R : s.E.R x = Real.exp (s.w y) * s.I.R y
  l : s.E.l x = s.I.P y / s.I.q y
  dw : HasDerivAt s.w (1 / s.I.q y) y
  f : ∀ z : ℝ, 0 < z → s.E.f x (2 * s.I.q y / z) = Real.exp (-s.w y) * s.I.f y z

/-- Support predicates at the indicated point. In E the secondary is
transverse (`z>e`), also for negative `q`. The primary tail is cut off at
the first zero; `q(h) ≠ 0` indicates there is none. -/
def GasI (s : Shot) (y : ℝ) : Prop :=
  ∀ z : ℝ, 0 < z → let e := energy (s.I.q y) z
  0 < s.I.f y z ↔ e ∈ s.prim ∨ -e ∈ s.sec

def GasE (s : Shot) (x : ℝ) : Prop :=
  ∀ z : ℝ, 0 < z → let e := energy (s.E.q x) z
  0 < s.E.f x z ↔ (e ∈ s.sec ∧ e < z) ∨
    (-e ∈ s.prim ∧ (s.h < x ∨ s.E.q s.h ≠ 0))

/-- Low-regularity frozen profiles, with the two-chart geometry. -/
structure Frozen (s : Shot) (lo : ℝ) : Prop where
  lo_lt : lo < s.h
  c_lower : -4 < s.c
  c_lt : s.c < s.Y - s.h
  frozenI : ∀ y, y < s.Y - s.h → s.I.FrozenAt y
  frozenE : ∀ x, lo < x → x < s.Y - s.c → s.E.FrozenAt x
  core : ∀ y, y ≤ -4 → s.I.CoreAt y
  matching : ∀ y, s.c < y → y < s.Y - s.h → s.Match y (s.Y - y)
  κ_pos : 0 < s.κ
  κ_le : s.κ ≤ 1
  kI_neg : ∀ y, y ≤ s.c → s.I.k y < 0
  qI_neg : ∀ y, y < s.c → s.I.q y < 0
  qI_c : s.I.q s.c = 0
  qI_pos : ∀ y, s.c < y → y < s.Y - s.h → 0 < s.I.q y
  qI_bound : ∀ y, -4 ≤ y → y < s.Y - s.h → |s.I.q y| ≤ 20
  qE_pos : ∀ x, s.h < x → x < s.Y - s.c → 0 < s.E.q x
  qE_bound : ∀ x, lo < x → x < s.Y - s.c → s.E.q x ∈ Ioo (-1) 20
  primary : s.prim ⊆ Ioo 1.7 1.8
  secondary : s.sec ⊆ Ioo 1000 2000
  gasI : ∀ y, y < s.Y - s.h → s.GasI y
  gasE : ∀ x, lo < x → x < s.Y - s.c → s.GasE x

variable {X : Type} [NormedAddCommGroup X] [NormedSpace ℝ X]

/-- Marker and overlap regularity in a family having the two-chart geometry. -/
structure Marks (n : ℕ) (F : X → Shot) (p : X) : Prop where
  c : ContDiffAt ℝ n (fun x => (F x).c) p
  Y : ContDiffAt ℝ n (fun x => (F x).Y) p
  h : ContinuousAt (fun x => (F x).h) p
  w : ∀ y, (F p).c < y → y < (F p).Y - (F p).h →
    ContDiffAt ℝ n (fun r : X × ℝ => (F r.1).w r.2) (p,y)

structure Low (n : ℕ) (F : X → Shot) (p : X) (lo : ℝ) : Prop extends Marks n F p where
  I : ∀ y, y < (F p).Y - (F p).h → LowAt n (fun u => (F u).I) p y
  E : ∀ x, lo < x → x < (F p).Y - (F p).c → LowAt n (fun u => (F u).E) p x

structure High (n : ℕ) (F : X → Shot) (p : X) (lo : ℝ) : Prop extends Marks n F p where
  I : ∀ y, y < (F p).Y - (F p).h → RegularAt n (fun u => (F u).I) p y
  E : ∀ x, lo < x → x < (F p).Y - (F p).c → RegularAt n (fun u => (F u).E) p x
  dlI : ∀ y, y < (F p).Y - (F p).h →
    HasDerivAt (F p).I.l ((F p).I.l y ^ 2 - (F p).I.D y) y
  dlE : ∀ x, lo < x → x < (F p).Y - (F p).c →
    HasDerivAt (F p).E.l ((F p).E.l x ^ 2 - (F p).E.D x) x

/-! ## Path of simple shots (SB Io1.2) -/

/-- Compact path to the anchor. It starts with empty gas (flat-space
stage) and has a uniform collar through the first E horizon. -/
structure Rolling (n : ℕ) (endShot : Shot) (F : ℝ → Shot) (lo : ℝ) : Prop where
  frozen : ∀ p, (F p).Frozen lo
  low : ∀ p, Low n F p lo
  final_high : High n (fun _ : ℝ => endShot) 0 lo
  fixed_h : ∀ p, (F p).h = endShot.h
  root : ∀ p, (F p).E.q endShot.h = 0
  rate : ∀ p, (F p).χ ∈ Ioc 0 1
  q_neg : ∀ p x, lo < x → x < endShot.h → (F p).E.q x < 0
  early : ∀ p, p ≤ 0 → F p = F 0
  start_prim : (F 0).prim = ∅
  start_sec : (F 0).sec = ∅
  late : ∀ p, 1 ≤ p → F p = endShot

def Accessible (n : ℕ) (s : Shot) : Prop :=
  ∃ F lo, Rolling n s F lo

/-! ## Working family (SB Xb1) -/

/-- Geometry near the double; `δ` is a fixed absolute ratio,
`ε` controls rates and lengths, `b` sets collar size, `m` is the shot
parameter (value at the local minimum in E). -/
structure Double (s : Shot) (δ ε b m : ℝ) : Prop extends Frozen s (-(2*b)) where
  b_range : b ∈ Ioo 0 1
  c_large : ε⁻¹ < s.c
  length_large : ε⁻¹ + 10 < s.Y - s.c
  length_ratio : δ * s.Y < s.Y - s.c
  prim : s.prim.Nonempty
  sec : s.sec.Nonempty
  κ_small : s.κ < ε
  value : s.E.q 0 = m
  k_zero : s.E.k 0 = 0
  convex : ∀ x, |x| < 2*b → deriv (deriv s.E.q) x ∈ Ioo 0.49 0.51
  third : |deriv (deriv (deriv s.E.q)) 0| ≤ 1000
  collar : ∀ x, b ≤ |x| → |x| < 2*b → 0 < s.E.q x
  h_range : s.h ∈ Ico 0 b
  h_zero : 0 ≤ m → s.h = 0
  h_split : m < 0 → 0 < s.h ∧ s.E.q s.h = 0

/-- Independence of detuning through the first horizon. -/
structure SameI (s t : Shot) : Prop where
  c : s.c = t.c
  q : ∀ y, y ≤ t.c → s.I.q y = t.I.q y
  k : ∀ y, y ≤ t.c → s.I.k y = t.I.k y
  R : ∀ y, y ≤ t.c → s.I.R y = t.I.R y
  l : ∀ y, y ≤ t.c → s.I.l y = t.I.l y
  f : ∀ y, y ≤ t.c → s.I.f y = t.I.f y

/-- A working family. Primary parameter `p : ℝ`; shot parameter `m`
lies in `|m| < radius p`. -/
structure Work (δ ε : ℝ) (n : ℕ) where
  shot : ℝ → ℝ → Shot
  radius : ℝ → ℝ
  b : ℝ → ℝ
  radius_pos : ∀ p, 0 < radius p
  smooth_radius : ContDiff ℝ ∞ radius
  smooth_b : ContDiff ℝ ∞ b
  geometry : ∀ p m, |m| < radius p → (shot p m).Double δ ε (b p) m
  high : ∀ p m, |m| < radius p → High n (Function.uncurry shot) (p,m) (-(2*b p))
  sameI : ∀ p m, |m| < radius p → (shot p m).SameI (shot p 0)
  access : ∀ p m, |m| < radius p → m < 0 → Accessible n (shot p m)
  tiny : ∀ a : ℝ, 0 < a → ∃ p ≥ 0, (shot p 0).κ < a

end Shot

class Shots : Prop where
  exists_work : ∃ δ : ℝ, 0 < δ ∧ ∀ ε : ℝ, 0 < ε → ∀ n : ℕ, Nonempty (Shot.Work δ ε n)

end
end

end OAI.MathematicalPhysics.VacuumCollapse.SmoothBranching.Sphere
