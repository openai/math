module

public import OAI.MathematicalPhysics.VacuumCollapse.IVSquareAPI
public import OAI.MathematicalPhysics.VacuumCollapse.SmoothBranching.Ha.Machine.Border.Defs
public import OAI.MathematicalPhysics.VacuumCollapse.IVDualMachine
meta import OAI.MathematicalPhysics.VacuumCollapse.Stabilization.Names

namespace OAI.MathematicalPhysics.VacuumCollapse.Stabilization

open scoped Names

open_stabilization_methods

open Stabilization

/-!
# Border for varying the periodic defect

A finite-rank border, specified by columns (`col`) and test functions
(`row`) determining controls and observations, respectively. Later
these will be periodic supported fields (Tube) in the expanding shop.
Keeping these fixed, we solve

    L w = f + emit b,      read w = x,

where L is the linearized wave residual. For variations of the base
we are interested in the linear defect D1 and quadratic defect D2:
the first two Taylor coefficients of b in the formal problem replacing
L by the nonlinear increment, with f = 0 (expand in x). Later we
normalize at a point with a neutral packet; here the defects are
defined in the entire border regime.

## API for the fixed trim defect

The trim is fixed at a reference point and assumed to give a regular
border problem there. For nearby reactor cells we can
continue to solve, test kernels and obstructions by the two defects,
and obtain regularity of those defects.

* `Wired`: test functions and columns are tube fields. Reading and
  regularity properties.
* `Primed`: high-frequency stability and trivial kernel at Wave 32.
  Existence, uniqueness, stability, deterministic high estimates
  at nearby cells and smoothness (box estimates through order ten)
  with respect to `dial`. The latter also for a version with two
  artificial source terms in the first and second variation problems:
  convenient for computing jets by testing formal solutions.
* `Backed`: complementary shop available, again with high-frequency
  stability. The test `Z` for reading off control coefficients from
  residuals also has high regularity in variation.
-/

set_option autoImplicit false

@[expose] public section
noncomputable section
open SmoothBranching
open scoped VacuumCollapse.Extensions.Matrix
open Stabilization.Branching

open Set SmoothBranching.Ha Stabilization.Branching.Ha Stabilization.Branching.Ha.Reactor SmoothBranching.Ha.Reactor SmoothBranching.Ground Stabilization.Branching.Ground SmoothBranching.Ultra Stabilization.Branching.Ultra SmoothBranching.EAlg Stabilization.Branching.EAlg Stabilization
open scoped Matrix.Norms.Elementwise SmoothBranching.FastInstances SmoothBranching.FastInstances.Elementwise

sb_fix_matrix

local notation "U" => Ground (Ten ℝ)

structure Trim (d : ℕ) where
  row : Fin d → U
  col : Fin d → U

namespace Trim

variable {d : ℕ} (t : Trim d)

def emit : V d →ₗ[ℝ] U := ∑ i, (LinearMap.proj i).smulRight (t.col i)

/-- Reading functional by spacetime pairing with rows
(extended to be linear on all fields). -/
def read (P : ℝ) : U →ₗ[ℝ] V d :=
  Classical.epsilon fun (L : U →ₗ[ℝ] V d) =>
    ∀ w, Continuous w.uncurry → ∀ i, L w i = brickPair 0 P (t.row i) w

def border (P : ℝ) : Machine.Border SymIx d := ⟨t.read P, t.emit⟩

/-- Border in the reversed clock. -/
def dual : Trim d := ⟨fun i => (t.col i).rev, fun i => (t.row i).rev⟩

variable (γ : ℕ) (P : ℝ) (h : Cell)

abbrev solve : Module.End ℝ (U × V d) :=
  (t.border P).solve (machine γ h) h.shop P

def Y : V d →ₗ[ℝ] U :=
  LinearMap.fst .. ∘ₗ t.solve γ P h ∘ₗ LinearMap.inr ..

def D1 : V d →L[ℝ] V d :=
  (LinearMap.snd .. ∘ₗ t.solve γ P h ∘ₗ LinearMap.inr ..).toContinuousLinearMap

def source (x y : V d) : U :=
  h.force2 γ (t.Y γ P h x) (t.Y γ P h y)

def Y₂ (x y : V d) : U :=
  (t.solve γ P h (t.source γ P h x y, 0)).1

def D2 : V d →L[ℝ] V d →L[ℝ] V d :=
  Classical.epsilon fun (Q : V d →L[ℝ] V d →L[ℝ] V d) =>
    ∀ x y, Q x y = (t.solve γ P h (t.source γ P h x y, 0)).2

/-- Pairing and support assumptions on the controls and readings. -/
structure Wired (c : Shop) (P : ℝ) (k : ℕ) : Prop where
  row (i : Fin d) : c.Tube P k (t.row i)
  col (i : Fin d) : c.Tube P k (t.col i)

/-- Reference point hypotheses: border controls, high-frequency
stability and absence of kernel for the supported periodic border. -/
structure Primed (k : ℕ) : Prop where
  firm : Firm γ P h k
  frozen : (h.ret γ P 0).Frozen (k - 20 : ℝ)
  wired : t.Wired h.shop P k
  noKernel : (t.border P).NoKernel (machine γ h) h.shop P 32

/-- Dual return problem on the complementary shrinking shop. -/
abbrev opposite (c : Shop) : Return SymIx :=
  ⟨(machine γ h).dual, c, P, 0⟩

structure Backed (k : ℕ) (c : Shop) : Prop extends t.Primed γ P h k where
  shops : h.shop.BackToBack c
  dual : (opposite γ P h c).Frozen (k - 100 : ℝ)

/-- Adjoint test, in the original clock. -/
def Z (c : Shop) : V d →ₗ[ℝ] U :=
  let r : U →ₗ[ℝ] U := { toFun := Ground.rev, map_add' := fun _ _ => rfl,
                          map_smul' := fun _ _ => rfl }
  r ∘ₗ LinearMap.fst .. ∘ₗ
    (t.dual.border P).solve (machine γ h).dual c P ∘ₗ LinearMap.inr ..

variable (k : ℕ)

structure WireFacts (c : Shop) (P : ℝ) (k : ℕ) : Prop where
  read {u} (hu : Continuous (Ground.uncurry u)) (i : Fin d) :
    t.read P u i = brickPair 0 P (t.row i) u
  emit (x : V d) : c.Tube P k (t.emit x)
  regular : (t.border P).Regular c P k

/-- Classical periodic equations for a supported solution. -/
structure Holds (j : ℕ) (f : U) (x : V d) (w : U) (b : V d) : Prop where
  tube : h.shop.Tube P j w
  eqn : (clip γ).deval h.scene h.u w = f + t.emit b
  read : t.read P w = x

structure Facts : Prop where
  solve {j : ℕ} (lo : 200 ≤ j) (hi : j ≤ k)
      {f} (hf : h.shop.Tube P j f) (x) :
    t.Holds γ P h (j-100) f x (t.solve γ P h (f, x)).1 (t.solve γ P h (f, x)).2
  solve_eq {j : ℕ} (lo : 100 ≤ j) {f x w b} (hw : t.Holds γ P h j f x w b) :
    t.solve γ P h (f, x) = (w, b)

  one (x) : t.Holds γ P h (k-100) 0 x (t.Y γ P h x) (t.D1 γ P h x)
  two (x y) :
    t.Holds γ P h (k-300) (t.source γ P h x y) 0 (t.Y₂ γ P h x y) (t.D2 γ P h x y)
  symm (x y) : t.D2 γ P h x y = t.D2 γ P h y x

/-- Triangular regularity estimate: sharpened for tracking high
derivatives of solutions by recursion. -/
def Cost (s : ℝ) (j : ℕ) (C : ℝ) : Prop :=
  ∀ ⦃f A x⦄, h.shop.Tube P 100 f →
    Tri (s-1) j univ f A → ‖x‖ ≤ A →
    Tri s (j+2) univ (t.solve γ P h (f, x)).1 (C * A) ∧
    ‖(t.solve γ P h (f, x)).2‖ ≤ C * A

abbrev g (c : Shop) (P : ℝ) (k d : ℕ) : Gauge (U × V d) :=
  .prod (c.tube P k) .ofNorm

/-- Defects with fictitious sources and row data. -/
def fake (f : (U × V d) × (U × V d)) : V d × V d :=
  let w := t.solve γ P h f.1
  (w.2, (t.solve γ P h (f.2.1 + h.force2 γ w.1 w.1, f.2.2)).2)

structure Turn : Prop where
  primed : ∀ᶠ q in (dialGauge P k).around h.dial,
    t.Primed γ P (h.edit q) (k-1)
  cost {s : ℝ} {j : ℕ} (lo : 32 ≤ s) (hj : j + 20 ≤ s) (hi : s + 20 ≤ k) :
    ∃ C > (0 : ℝ), ∀ᶠ q in (dialGauge P k).around h.dial,
      t.Cost γ P (h.edit q) s j C
  D1 : (dialGauge P k).SmoothNear .ofNorm 9 (fun q => t.D1 γ P (h.edit q)) h.dial
  D2 : (dialGauge P k).SmoothNear .ofNorm 9 (fun q => t.D2 γ P (h.edit q)) h.dial
  fake (x : V d) :
    ((dialGauge P k).prod ((g h.shop P k d).prod (g h.shop P k d))).SmoothNear .ofNorm 9
      (fun a => t.fake γ P (h.edit a.1) a.2) (h.dial, (0, x), (0, 0))

structure Uses : Prop extends t.Facts γ P h k where
  of_le {j} (lo : HubLevel j) (hi : j ≤ k) : t.Primed γ P h j
  near {v : Hy Cell} (hv : HubNear γ P h k v) :
    Ev (t.Primed γ P v k)
  turn (lo : HubLevel (k-1)) (hs : Strong γ P h k) : t.Turn γ P h k

  Y_sol (hD : t.D1 γ P h = 0) (x) :
    (machine γ h).Sol h.shop 32 univ 0 (t.Y γ P h x)
  Y_inj (x) (hx : ∀ s, EqOn (t.Y γ P h x s) 0 h.shop.out) : x = 0
  Y_limit {v : Hy Cell} (hv : HubNear γ P h k v) (x : V d) :
    (t.Y γ P v x).pair 0 - (t.Y γ P h x).pair 0 ≺₀g[h.shop.state 32 0] 1

open scoped Matrix

variable (c : Shop)

structure Tests : Prop where
  of_le {j} (lo : HubLevel j) (hi : j ≤ k) : t.Backed γ P h j c
  tube (a) : c.Tube P (k-300) (t.Z γ P h c a)

  /-- Pairing with control columns. -/
  col (a) (i) : brickPair 0 P (t.Z γ P h c a) (t.col i) = a i

  /-- Obstruction identity, also without imposing any finite border equations. -/
  test {w} (hw : h.shop.Tube P 100 w) (a) :
    brickPair 0 P (t.Z γ P h c a) ((clip γ).deval h.scene h.u w) =
      a ⬝ᵥ t.D1 γ P h (t.read P w)

  turn (lo : HubLevel (k-1)) (hs : Strong γ P h k) :
    ∀ᶠ q in (dialGauge P k).around h.dial, t.Backed γ P (h.edit q) (k-1) c
  smooth (lo : HubLevel (k-1)) (hs : Strong γ P h k) (a) :
    (dialGauge P k).SmoothNear (Cyclic P (k-500)) 9 (fun q => t.Z γ P (h.edit q) c a) h.dial

  Z_sol (hD : t.D1 γ P h = 0) (a) :
    (machine γ h).dual.Sol c 32 univ 0 (t.Z γ P h c a).rev
  Z_inj (a) (ha : ∀ s, EqOn (t.Z γ P h c a s) 0 c.out) : a = 0

class API : Prop where
  wires {d : ℕ} {t : Trim d} {c P k} (ht : t.Wired c P k)
      (lo : 100 ≤ k) (hp : 1 ≤ P) : t.WireFacts c P k
  uses {d : ℕ} {t : Trim d} {γ P h k} (ht : t.Primed γ P h k) :
    t.Uses γ P h k
  tests {d : ℕ} {t : Trim d} {γ P h k c} (ht : t.Backed γ P h k c) :
    t.Tests γ P h k c

namespace Wired

export Stabilization.Trim.API (wires)
end Wired
namespace Primed

export Stabilization.Trim.API (uses)
end Primed
namespace Backed

export Stabilization.Trim.API (tests)
end Backed

end Trim

end
end

end OAI.MathematicalPhysics.VacuumCollapse.Stabilization
