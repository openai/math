module

public import OAI.MathematicalPhysics.VacuumCollapse.SmoothBranching.Geometry.PoleDefs
public import OAI.MathematicalPhysics.VacuumCollapse.SmoothBranching.Micro.SignRayDefs
public import Mathlib.MeasureTheory.Integral.IntervalIntegral.Basic

/-!
# Packet lemma: geometry for conormal analysis

For Hg3.3–3.4.

* `Axis`: horizon data on the torus: Hamiltonian `p` (sign of `Bichar`)
  and a high finite regularity invariant sheet, with pole rates and
  optional finitely many bridge rays.
* `Tube`: collar, normal variable `b`, model transport field `v`, with
  the same Hamiltonian through first order on the radial set.
* `Generators`: a finite system of symbols for conormal regularity.
  They generate the homogeneous ideal of the radial set, and have
  controlled transport growth on the periodic rays.

Only dynamics/geometry, no quantizations yet.
All objects standard.
-/

namespace OAI.MathematicalPhysics.VacuumCollapse.SmoothBranching.Stab.Packet

set_option autoImplicit false
set_option genSizeOf false
set_option genInjectivity false

@[expose] public section
noncomputable section

open scoped Extensions.Matrix

open Geometry Micro Set Filter
open scoped Topology ContDiff Matrix Matrix.Norms.Elementwise
open scoped FastInstances FastInstances.Elementwise

sb_fix_matrix

/-- Periodic-in-space coefficient of finite regularity. -/
structure Smooth {E : Type} [NormedAddCommGroup E] [NormedSpace ℝ E]
    (k : ℕ) (f : ℝ → V 3 → E) : Prop where
  cd : ContDiff ℝ k (Function.uncurry f)
  per (t) : TPer (f t)

def divergence (v : V 3 → V 3) (x : V 3) : ℝ := ∑ i, pd i v x i

/-- Phase on the spatial universal cover. -/
abbrev Ph := V 3 × V 3

structure Axis where
  g : Bichar.Met
  P : ℝ
  a : ℕ
  h : Sheet
  src : ℝ → V 3
  sink : ℝ → V 3
  κ : ℝ
  slow : V 2
  k : ℝ
  p : ℝ → Ph → ℝ
  bridges : Set Ph

namespace Axis

variable (a : Axis)

structure Good : Prop where
  pole : a.h.Pole a.g a.P a.a a.src a.sink a.κ a.slow a.k
  common : Frame.common a.a ≤ 0.0001
  small : a.κ ≤ 1
  facing (t x) : rad x = 1 → 0 < a.h.facing t x
  inside (t x) : rad x = 1 → a.h.r t x < 0.133
  metric (t x) : rad x = 1 → ContDiffAt ℝ 130000 a.g (a.h.pt t x)
  reg : a.h.Reg 120000
  ham : Hamilton univ 120000 a.p
  period : Function.Periodic a.p a.P
  /-- The two ray flows agree near the sheet. -/
  agree (s x t) : rad x = 1 →
    ∀ᶠ z in 𝓝 (a.h.phase s x), ray a.p s z t = Bichar.ray a.g s z t
  finite : a.bridges.Finite
  bridge {z : Ph} : z ∈ a.bridges →
    rad z.1 < 0.133 ∧ rad z.2 = 1 ∧ ray a.p 0 z a.P = z ∧
    ∀ x, rad x = 1 → z ≠ a.h.phase 0 x

def source := a.h.phase 0 (a.src 0)
def south := a.h.phase 0 (a.sink 0)

def fixed : Set Ph := {a.source, a.south} ∪ a.bridges

variable {E : Type} [NormedAddCommGroup E] [NormedSpace ℝ E]

/-- Vanishes on the lifted sheet (test at unit covector). -/
def Zero (A : ℝ → Ph → E) : Prop :=
  ∀ s x, rad x = 1 → A s (a.h.phase s x) = 0

/-- Also with one phase derivative, i.e., vanishes at least quadratically. -/
def Double (A : ℝ → Ph → E) : Prop :=
  a.Zero A ∧ ∀ s x, rad x = 1 → fderiv ℝ (A s) (a.h.phase s x) = 0

/-- Collar coordinates (central representative). -/
def loc (t : ℝ) (x : V 3) (b : ℝ) : V 3 :=
  (a.h.r t x + b / a.h.facing t x) • angle x

def gap (t : ℝ) (y : V 3) : ℝ :=
  a.h.facing t (angle y) * a.h.gap (tx t y)

/-- Model transport in the collar: (`x`,`b`) ↦ (`step`,`m*b`). -/
def path (s : ℝ) (x : V 3) (b : ℝ) (t : ℝ) : V 3 :=
  a.loc t (a.h.step a.g s x t) (a.h.m a.g s x t * b)

end Axis

/-! ## Collar and model -/

structure Tube where
  ε : ℝ
  b : ℝ → V 3 → ℝ
  v : ℝ → V 3 → V 3

namespace Tube
variable (u : Tube) (a : Axis)

/-- Integrated divergence along an orbit. -/
def logJac (θ : ℝ → V 3) : ℝ :=
  ∫ t in (0:ℝ)..a.P, divergence (u.v t) (a.h.phase t (θ t)).1

structure Good : Prop where
  pos : 0 < u.ε
  smooth_b : Smooth 110000 u.b
  smooth_v : Smooth 110000 u.v
  periodic_b : Function.Periodic u.b a.P
  loc_b (t x r) : rad x = 1 → |r| ≤ u.ε → u.b t (a.loc t x r) = r
  repr (t y) : ‖y‖ ≤ 1/2 → |u.b t y| ≤ u.ε →
    rad (angle y) = 1 ∧ a.loc t (angle y) (u.b t y) = y
  germ (t x) : rad x = 1 → u.b t =ᶠ[𝓝 (a.h.phase t x).1] a.gap t
  grad (t x) : rad x = 1 → SmoothBranching.grad (u.b t) (a.h.phase t x).1 = a.h.p t x
  extend {E : Type} [NormedAddCommGroup E] [NormedSpace ℝ E]
    [FiniteDimensional ℝ E] (k : ℕ) (hk : k ≤ 110000) (f : ℝ → V 3 → E) :
    (∀ t x, rad x = 1 → ContDiffAt ℝ k (Function.uncurry f) (t,x)) →
    ∃ g, Smooth k g ∧ ∀ t x r, rad x = 1 → |r| ≤ u.ε → g t (a.loc t x r) = f t x
  path (s x r t) : rad x = 1 → |a.h.m a.g s x t * r| ≤ u.ε →
    HasDerivAt (a.path s x r) (u.v t (a.path s x r t)) t
  match_ham : a.Double fun t z => a.p t z - u.v t z.1 ⬝ᵥ z.2
  log_src : u.logJac a a.src = (a.κ + a.slow 0 + a.slow 1) * a.P
  log_sink : |u.logJac a a.sink - a.k * a.P| ≤ 0.002 * a.κ * a.P

end Tube

/-! ## Generator symbols -/

structure Generators where
  A : Fin 4 → ℝ → Ph → ℝ
  C : ℝ → Ph → Matrix (Fin 4) (Fin 4) ℂ

namespace Generators

variable (u : Generators) (a : Axis)

structure Good : Prop where
  path (i) : HPath univ 110000 1 (u.A i)
  period (i) : Function.Periodic (u.A i) a.P
  zero (i) : a.Zero (u.A i)
  /-- Linear transport coupling. -/
  coupling : HPath univ 105000 0 u.C
  advect (t : ℝ) (z : Ph) (hz : z.2 ≠ 0) (i) :
    ((hTime (u.A i) t z + hamApply (a.p t) (u.A i t) z : ℝ) : ℂ) =
      ∑ j, u.C t z i j * u.A j t z
  /-- Growth rate of powers of backward one-period coupling transport,
  at the periodic rays. -/
  growth (z : Ph) (hz : z ∈ a.fixed) : ∃ C, ∀ n : ℕ,
    ‖rayAmp a.p u.C a.P z 0 ^ n‖ ≤ C * Real.exp (0.002 * a.κ * n * a.P)
  divide {E : Type} [NormedAddCommGroup E] [NormedSpace ℝ E]
    [FiniteDimensional ℝ E] {k : ℕ} {m : ℝ} {f : ℝ → Ph → E} :
    k ≤ 105000 → HPath univ (k+1) m f → a.Zero f →
    ∃ g : Fin 4 → ℝ → Ph → E, (∀ i, HPath univ k (m-1) (g i)) ∧
      (∀ t (z : Ph), z.2 ≠ 0 → f t z = ∑ i, u.A i t z • g i t z) ∧
      (a.Double f → ∀ i, a.Zero (g i))

end Generators

class TubeAPI : Prop where
  tube {a : Axis} : a.Good → ∃ u : Tube, u.Good a

class GeneratorAPI : Prop where
  generators {a : Axis} : a.Good → ∃ u : Generators, u.Good a

end
end

end OAI.MathematicalPhysics.VacuumCollapse.SmoothBranching.Stab.Packet
