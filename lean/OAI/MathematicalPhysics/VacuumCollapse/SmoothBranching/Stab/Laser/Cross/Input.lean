module

public import OAI.MathematicalPhysics.VacuumCollapse.SmoothBranching.Ultra.JetAt
public import OAI.MathematicalPhysics.VacuumCollapse.SmoothBranching.ManBase
public import Mathlib.Analysis.Complex.Basic

/-!
# Slow background for crossing WKB

One short flow-box along a ray segment. Used for transverse propagation as in Hm3.
The geometry input here corresponds to Visible I2.1. We use an auxiliary propagation
parameter `s` beside spacetime, solving Hamilton-Jacobi and transports also on germs up to
any wedge boundary being used. Wave parametrices later use this same parameter.

* The segment is the *standard* central trajectory for a Hamiltonian, in either time
  orientation. The actual principal coefficients may be varying.
* Work over a window, usually the halo of the segment or a narrower tube. A smooth "under"
  sheet; and a second sheet which may be matched to the first in part of the tube and/or
  differ by a wedge-order term in an overlap band.
* Besides these purely symbol estimates, keep support information via a "core" where
  transported amplitudes may live (tighter than the window shrunk from the outside).

All objects at `Hy` indexes are ordinary functions, equations required as germ identities
when needed so repeated differentiation is legitimate. No assumption of genuine C^∞ on
varying functions.
-/

namespace OAI.MathematicalPhysics.VacuumCollapse.SmoothBranching.Stab.Laser.Cross

set_option genSizeOf false
set_option genInjectivity false

set_option autoImplicit false

@[expose] public section
noncomputable section
open scoped Extensions.Matrix

open Filter Topology Ultra
open scoped Matrix Matrix.Norms.Elementwise FastInstances FastInstances.Elementwise

sb_fix_matrix

/-- A passage (soon in either aligned or Eulerian coordinates). -/
structure Passage where
  H : ℝ
  σ : ℝ
  x : ℝ → V 4
  p : ℝ → V 4

namespace Passage

variable (P : Passage)

structure Good : Prop where
  pos : 0 < P.H
  sign : P.σ = 1 ∨ P.σ = -1
  cont (s) : s ∈ Set.Icc 0 P.H → ContinuousAt P.x s

def Here (z : Hy (V 5)) : Prop :=
  Ev (z 0 ∈ Set.Icc 0 P.H)

def dist (z : V 5) : ℝ := ‖sp z - P.x (z 0)‖

def Halo (z : Hy (V 5)) : Prop := P.Here z ∧ P.dist z ≺ 1

end Passage

/-- `Bool` sheet arguments: false = under, true = actual. Everything internal except
`under` and `core`. The second sheet over `under` is the union of a matching and a band part.
`d` depth and `w` weight may both be identically one. In true wedge passages `d` is tiny and
`w` a high power of `d` on the band. The lengths `L` are between depth and one; all three are
used only on the band. -/
structure Window where
  under : Hy (V 5) → Prop
  lower : Hy (V 5 → Prop)
  band : Hy (V 5 → Prop)
  d : Hy (V 5 → ℝ)
  w : Hy (V 5 → ℝ)
  L : Hy (V 5 → V 5)
  core : Bool → Hy (V 5) → Prop

abbrev Pair (E : Type*) := Hy (Bool → V 5 → E)

variable {E : Type*} {ι : Type} [Fintype ι]

namespace Window

variable (W : Window)

def Low (z : Hy (V 5)) : Prop := W.under z ∧ Ev (W.lower z)
def Band (z : Hy (V 5)) : Prop := W.under z ∧ Ev (W.band z)

def Here (i : Bool) (z : Hy (V 5)) : Prop :=
  match i with
  | false => W.under z
  | true => W.Low z ∨ W.Band z

structure NormalAt (z : Hy (V 5)) : Prop where
  d_pos : Ev (0 < W.d z)
  d_le : W.d z ≲ 1
  w_pos : Ev (0 < W.w z)
  w_le : W.w z ≲ W.d z ^ 3
  L_pos (i : Fin 5) : Ev (0 < W.L z i)
  d_L (i : Fin 5) : W.d z ≲ W.L z i
  L_le (i : Fin 5) : W.L z i ≲ 1

def Normal : Prop := ∀ z : Hy (V 5), W.Band z → W.NormalAt z

/-- No weighting needed (e.g. line crossing). -/
def Flat : Prop :=
  ∀ z : Hy (V 5), W.Band z → Ev (W.d z = 1 ∧ W.w z = 1 ∧ W.L z = 1)

/-- Core tight within segment halo. Also ensures halo is available for construction. -/
structure Tight (P : Passage) : Prop where
  under : ∀ z : Hy (V 5), P.Halo z → W.under z
  core : ∃ r : Hy ℝ, Ev (0 < r) ∧ r ≺ 1 ∧
    ∀ i (z : Hy (V 5)), W.Here i z → W.core i z → P.Halo z → Ev (P.dist z ≤ r)

def Holds (r : Hy (Bool → V 5 → Prop)) : Prop :=
  ∀ i (z : Hy (V 5)), W.Here i z → Ev (∀ᶠ y in 𝓝 z, r i y)

def Agree (f g : Pair E) : Prop :=
  ∀ i (z : Hy (V 5)), W.Here i z → Ev (f i =ᶠ[𝓝 z] g i)

/-- Launch equality on slice (on both sheets). -/
def Initial (f : Pair E) (c : Hy (V 4 → E)) : Prop :=
  ∀ i (z : Hy (V 5)), W.Here i z → Ev (z 0 = 0) → Ev (f i z = c (sp z))

def Supported [Zero E] (f : Pair E) : Prop :=
  ∀ i (z : Hy (V 5)), W.Here i z → ¬ W.core i z → Ev (f i =ᶠ[𝓝 z] fun _ => 0)

/-- `w1` is weight for amplitude and first-order coefficients;
`w2` for potential; `wHJ` for phase. -/
def w1 : Hy (V 5 → ℝ) := fun z => W.w z / W.d z
def w2 : Hy (V 5 → ℝ) := fun z => W.w z / W.d z ^ 2
def wHJ : Hy (V 5 → ℝ) := fun z => W.w z * W.d z

variable [NormedAddCommGroup E] [NormedSpace ℝ E]

def ScaledAt (b : Budget) (r : Hy ℝ) (f : Hy (V 5 → E)) (z : Hy (V 5)) : Prop :=
  AllJetAt b r (fun y => f (z + W.L z * y)) 0

/-- Base symbol estimate. -/
structure Bounds (b : Budget) (r : Hy ℝ) (wt : Hy (V 5 → ℝ)) (f : Pair E) : Prop where
  under : ∀ z : Hy (V 5), W.under z → AllJetAt b r (f false) z
  low : ∀ z : Hy (V 5), W.Low z → Ev (f true =ᶠ[𝓝 z] f false)
  band : ∀ z : Hy (V 5), W.Band z → W.ScaledAt b (r * wt z) (fun y => f true y - f false y) z

end Window

/-- Spacetime gradient only (skip the auxiliary parameter). -/
def cov (φ : V 5 → ℝ) (z : V 5) : V 4 :=
  fun i => pd i.succ φ z

/-- Transport applied with indicated velocity. -/
def transport [NormedAddCommGroup E] [NormedSpace ℝ E] (σ : ℝ)
    (v : V 4) (f : V 5 → E) (z : V 5) : E :=
  σ • pd 0 f z + ∑ i : Fin 4, v i • pd i.succ f z

/-- Vector field of phase `φ` in transport with principal matrix `A`. -/
def velocity (A : Pair (Mat 4 4)) (φ : Pair ℝ) : Pair (V 4) :=
  fun i z => (2 : ℝ) • (A i z *ᵥ cov (φ i) z)

namespace Window

variable (W : Window)

/-- Eikonal solution, with phase tracking. -/
structure Eikonal (P : Passage) (A : Pair (Mat 4 4))
    (ξ : Hy (V 4 → ℝ)) (φ : Pair ℝ) : Prop where
  bounds : W.Bounds .base 1 W.wHJ φ
  initial : W.Initial φ ξ
  solves : W.Holds fun i z => P.σ * pd 0 (φ i) z +
    dotProduct (cov (φ i) z) (A i z *ᵥ cov (φ i) z) = 0
  tracks : ∀ i (z : Hy (V 5)), W.Here i z → ‖cov (φ i) z - P.p (z 0)‖ ≺ 1

/-- Geometry input: transport solver. The scalar equation is used for phase corrections;
no support condition there. For the system we allow launch either zero or fixed data `c` (at
unit scale only). -/
structure Transports (σ : ℝ) (b : Budget) (v : Pair (V 4))
    (c : Hy (V 4 → ι → ℂ)) : Prop where
  scalar (r : Hy ℝ) (F : Pair ℝ) (_ : Ev (0 < r)) (_ : W.Bounds b r W.w F) :
    ∃ f : Pair ℝ, W.Bounds b r W.wHJ f ∧ W.Initial f (fun _ => 0) ∧
      W.Agree (fun i z => transport σ (v i z) (f i) z) F
  system (M : Pair (Matrix ι ι ℂ)) (r : Hy ℝ) (F : Pair (ι → ℂ))
    (launch : Bool) (_ : W.Bounds .base 1 W.w1 M) (_ : Ev (0 < r))
    (_ : W.Bounds b r W.w2 F) (_ : W.Supported F) (_ : launch = true → Ev (r = 1)) :
    ∃ f : Pair (ι → ℂ), W.Bounds b r W.w1 f ∧ W.Supported f ∧
      W.Initial f (if launch then c else fun _ => 0) ∧
      W.Agree (fun i z => transport σ (v i z) (f i) z + M i z *ᵥ f i z) F

end Window

/-- Launch amplitude datum. -/
structure Kick (b : Budget) (x : V 4) (c : Hy (V 4 → ι → ℂ)) : Prop where
  supp : ∀ y : Hy (V 4), Ev (y ∈ tsupport c) → ‖y - x‖ ≺ 1
  jets : ∀ y : Hy (V 4), AllJetAt b 1 c y

theorem Kick.radius {b : Budget} {x : V 4} {c : Hy (V 4 → ι → ℂ)} (h : Kick b x c) :
    ∃ r : Hy ℝ, Ev (0 < r) ∧ r ≺ 1 ∧ Ev (∀ y ∈ tsupport c, ‖y - x‖ ≤ r) := by
  obtain ⟨r, hr, hp, h⟩ := Budget.base.uniform_little (fun y => y ∈ tsupport c)
    (fun y => ‖y - x‖) (fun _ => 1)
    (fun y hy => Or.inr (Budget.strict_base.mpr (h.supp y hy)))
  refine ⟨r, hp, Budget.strict_base.mp hr, ?_⟩
  simpa only [abs_norm, abs_one, mul_one] using h

end
end

end OAI.MathematicalPhysics.VacuumCollapse.SmoothBranching.Stab.Laser.Cross
