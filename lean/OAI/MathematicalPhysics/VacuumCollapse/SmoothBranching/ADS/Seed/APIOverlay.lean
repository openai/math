module

public import OAI.MathematicalPhysics.VacuumCollapse.SmoothBranching.ADS.Seed.APIPattern
public import OAI.MathematicalPhysics.VacuumCollapse.SmoothBranching.ADS.Seed.SteadyAt
public import OAI.MathematicalPhysics.VacuumCollapse.SmoothBranching.Ultra.BudgetScale

/-!
# Overlay, perturbative evolution at a gate

Contract. Used in constructing a pattern and in insertions (ADS seed,
probe, tube). On the compact slab, up to some time, given an
approximate solution inside a gate surface, we solve exactly inside
while maintaining agreement through that surface. The guide fields
are required to solve **exactly** near the surface, but not in the
rest of the exterior. We do not need to specify a width on which
they are exact.

* `Basin`: cylinder and gate.
* `Overlay.Ink` is an input family with guide. Conditions include
  `SteadyAt` estimates through all standard orders, controlled
  growth allowed at high orders, and a small PEC residual at
  moderate orders.
* `Overlay.Starts` is the requirement on the spatial data within
  that family. **When this is met**, the `OverlayAPI` provides a
  successful `Finish`: a family of exact solutions inside, with
  correction estimates through all standard orders.
* For applications patching the bottom data, see `Patchable`:
  one will arrange `Starts` without changing data outside a prescribed
  radial footprint.
-/

namespace OAI.MathematicalPhysics.VacuumCollapse.SmoothBranching.ADS.Seed

set_option autoImplicit false
set_option genSizeOf false
set_option genInjectivity false

@[expose] public section
noncomputable section

open scoped VacuumCollapse.Extensions.Matrix

open Set Filter CEFE Ultra
open scoped ContDiff Topology Matrix.Norms.Elementwise
open scoped FastInstances FastInstances.Elementwise FastInstances.Normed
sb_fix_matrix

/-- Cylinder with gate; length may be shorter than slab. -/
structure Basin where
  top : ℝ
  k : ℝ
  level : ℝ

def foot : Set (V 3) := {y | rad y ≤ 0.29}

namespace Basin

variable (B : Basin) (D : Deck)

structure Admissible : Prop where
  top : B.top ∈ Icc 0.03 0.25
  k : B.k ∈ Icc 0 0.01
  level : |B.level| ≤ 0.029

def cyl : Set (V 4) := {x ∈ slab | x 0 ≤ B.top}

def inside : Set (V 4) := {x ∈ B.cyl | B.level ≤ D.gate B.k x}

def outside : Set (V 4) := {x ∈ B.cyl | D.gate B.k x ≤ B.level}

def gate : Set (V 4) := {x ∈ B.cyl | D.gate B.k x = B.level}

end Basin

/-- PEC residual including tractor norm discrepancy. -/
def mismatch (κ : ℝ) (u : V 4 → Raw) (x : V 4) : ℝ × Res :=
  ((u x).I.dot (u x).I - κ, unsplitAt u x 0)

namespace Overlay

variable {P : Type} [TopologicalSpace P]

/-! Inputs below:
* Fixed deck D, possibly varying basin B.
* σ positive infinitesimal, residual scale.
* T ≥ 1, cost per additional derivative at high order.
* κ, cosmological number.
* z family of guides.
-/

section Real

variable (D : Deck) (B : Basin) (κ : ℝ) (z : P → V 4 → Raw)

/-- Exact conditions on guide fields. -/
structure Fits : Prop where
  admissible : B.Admissible
  runs : Runs z B.cyl
  solves : ∀ᶠ x in 𝓝ˢ (B.gate D), ∀ p, TrueAt κ (z p) x
  spacelike : ∀ x ∈ B.gate D, ∀ p, D.Spacelike B.k x (z p x).metric

/-- Exact requirements on spatial data. -/
structure Cut (v : P → V 3 → RawSp) : Prop where
  runs : Runs v foot
  solves : ∀ᶠ y in 𝓝ˢ (tx 0 ⁻¹' B.inside D), ∀ p, ExactSp (v p) κ y 0
  agrees : ∀ᶠ y in 𝓝ˢ (tx 0 ⁻¹' B.outside D), ∀ p, v p y = cutSp (z p) 0 y

/-- Exact requirements on output family. -/
structure End (v : P → V 3 → RawSp) (u : P → V 4 → Raw) : Prop where
  runs : Runs u B.cyl
  solves : ∀ᶠ x in 𝓝ˢ (B.inside D), ∀ p, TrueAt κ (u p) x
  agrees : ∀ᶠ x in 𝓝ˢ (B.outside D), ∀ p, u p x = z p x
  bottom : ∀ᶠ y in 𝓝ˢ foot, ∀ p, cutSp (u p) 0 y = v p y
  parity (p) : twist (z p) =ᶠ[𝓝ˢ B.cyl] z p →
    (∀ᶠ y in 𝓝ˢ foot, paritySp (v p (-y)) = v p y) →
      twist (u p) =ᶠ[𝓝ˢ B.cyl] u p

end Real

variable (D : Deck) (B : Hy Basin) (σ T κ : Hy ℝ) (z : Hy (P → V 4 → Raw))

/-- Input requirements up to spatial data. -/
structure Ink : Prop where
  deck : D.Good
  pos : Ev (0 < σ)
  small : σ ≺ 1
  one_le : Ev (1 ≤ T)
  fits : Ev (Fits D B κ z)
  robust (p : Hy P) (x : Hy (V 4)) : Ev (x ∈ B.cyl) →
    ∃ m, Thread m 0 ∧ Near (𝓝 m) (z p x).cof
  steady (p : Hy P) (x : Hy (V 4)) : Ev (x ∈ B.cyl) →
    SteadyAt 5000 T (z p) x
  residual (p : Hy P) (x : Hy (V 4)) : Ev (x ∈ B.inside D) →
    JetAt .base 5000 σ (mismatch κ (z p)) x

/-- Spatial data requirements. -/
structure Starts (v : Hy (P → V 3 → RawSp)) : Prop where
  cut : Ev (Cut D B κ z v)
  steady (p : Hy P) (y : Hy (V 3)) : Ev (y ∈ foot) →
    SteadyAt 3000 T (v p) y
  close (p : Hy P) (y : Hy (V 3)) : Ev (y ∈ foot) →
    JetAt .base 3000 σ (v p - cutSp (z p) 0) y

structure Finish (v : Hy (P → V 3 → RawSp)) (u : Hy (P → V 4 → Raw)) : Prop where
  result : Ev (End D B κ z v u)
  close (p : Hy P) (x : Hy (V 4)) : Ev (x ∈ B.cyl) →
    TiltAt (Budget.subpow 0 σ⁻¹) σ (fun _ => T) (u p - z p) x

/-- Extra input requirements for patching data (in addition to `Ink`).
The patch is to be within radius `r`. A reference solution `w` is given
(which will have suitable nondegeneracy on the bottom), and the guide's
bottom data must be close to that of `w`. -/
structure Patchable (r : ℝ) (w : V 4 → Raw) : Prop where
  cosmo : κ ≲ σ
  radius : r ∈ Icc 0.1 0.2
  disk : Ev (∀ y : V 3, rad y ≤ r → B.level < D.gate B.k (tx 0 y))
  exact : Ev (∀ y : V 3, tx 0 y ∈ B.inside D → r < rad y →
    ∀ p, ExactSp (cutSp (z p) 0) κ y 0)
  near (p : Hy P) (y : Hy (V 3)) : Ev (y ∈ foot) →
    jnorm 100 (cutSp (z p) 0 - cutSp w 0) y ≺ 1

/-- The ability to arrange `Starts` over a `Patchable` input. -/
def PatchStep (r : ℝ) : Prop :=
  ∃ v : Hy (P → V 3 → RawSp), Starts D B σ T κ z v ∧
    Ev (∀ᶠ y in 𝓝ˢ foot, r ≤ rad y → ∀ p, v p y = cutSp (z p) 0 y)

end Overlay

open Overlay

class OverlayAPI : Prop where
  solve
      {P : Type} [TopologicalSpace P] [CompactSpace P] [FirstCountableTopology P]
      [Nonempty P]
      {D : Deck} {B : Hy Basin} {σ T κ : Hy ℝ} {z : Hy (P → V 4 → Raw)}
      {v : Hy (P → V 3 → RawSp)}
      (hz : Ink D B σ T κ z)
      (hv : Starts D B σ T κ z v) :
    ∃ u : Hy (P → V 4 → Raw), Finish D B σ T κ z v u

end
end

end OAI.MathematicalPhysics.VacuumCollapse.SmoothBranching.ADS.Seed
