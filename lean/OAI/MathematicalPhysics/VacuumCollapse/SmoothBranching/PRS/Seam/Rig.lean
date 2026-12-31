module

public import Mathlib.Analysis.Normed.Operator.Compact.Basic
public import Mathlib.Topology.ContinuousMap.Bounded.Normed
public import OAI.MathematicalPhysics.VacuumCollapse.SmoothBranching.PRS.Seam.Column

/-!
# Paired cap mode test: one-side abstraction

PRS I.D.5. Fix the mode exp(−λs). The unknown in the fixed point
equation lives in an abstract space X. Controls are two scalars
and seam brightness-root profile, varied with z / √(2q) fixed
(the variable in the profile here is z in the background). Assume
the pure X-update is compact.

A `Rig` packages the following information on the linearization.

* A fixed point gives homogeneous radial EF perturbations,
  satisfying transport along rays and balances at the seam.
* Certain metric responses are defined even for inputs that don't
  give fixed points, with compactness.

The mode result (`Mode.Testing`) gives surjectivity of linearized
residuals from this information. Single-side, live station;
center-normalized y and fields. Raw seam is y = m.
-/

namespace OAI.MathematicalPhysics.VacuumCollapse.SmoothBranching.PRS.Seam

set_option autoImplicit false
set_option genSizeOf false
set_option genInjectivity false

@[expose] public section

noncomputable section

open Set Filter Topology MeasureTheory
open scoped ContDiff FastInstances

open Sphere

namespace Column
variable (h : Column) (r : Radial) (lam : ℂ)

/-- Low regularity through the horizon, including a weak
growth bound on g toward z = 0. -/
structure Low (y : ℝ) : Prop where
  u : ContinuousAt h.u y
  v : ContDiffAt ℝ 1 h.v y
  w : ContDiffAt ℝ 1 h.w y
  d : ContinuousAt h.d y
  p : ContinuousAt h.p y
  g : ∀ z, 0 < z → ContinuousAt (Function.uncurry h.g) (y,z)
  bound : ∃ C, ∀ᶠ t in 𝓝 y, ∀ z, 0 < z → z * ‖h.g t z‖ ≤ C

/-- All metric variables zero. -/
def Vanish (y : ℝ) : Prop :=
  h.u y = 0 ∧ h.v y = 0 ∧ h.w y = 0 ∧ h.d y = 0 ∧ h.p y = 0

/-- Weak transport statement; arbitrary parametrization with
continuous speed b. -/
def Transport (I : Set ℝ) : Prop :=
  ∀ (y z b : ℝ → ℝ) (t : ℝ), y t ∈ I → 0 < z t →
    (∀ᶠ s in 𝓝 t, ContinuousAt b s ∧
      HasDerivAt y (b s * ((z s)^2/2 + r.q (y s))) s ∧
      HasDerivAt z (b s * (-r.k (y s) * z s)) s) →
    HasDerivAt (fun s => h.g (y s) (z s))
      (b t * ((1+lam)*h.g (y t) (z t) - h.v (y t) * Pair.fy r (y t) (z t)
        + h.w (y t) * z t * Pair.fz r (y t) (z t))) t

/-- Homogeneous perturbation conditions through an EF interval.
Rows imposed only away from the horizon. -/
structure Weak (I : Set ℝ) (c m : ℝ) : Prop where
  low : ∀ y ∈ I, h.Low y
  rows : ∀ y ∈ I, y ≠ c → h.Rows r y
  transport : h.Transport r lam I
  band : ∀ y ∈ I, ∀ z, 0 < z → h.g y z ≠ 0 → r.f y z ≠ 0
  seam : h.Balances r lam m

/-- Gas seam response including change of argument. -/
def Injected (m : ℝ) (b : ℝ → ℂ) : Prop :=
  ∀ z, 0 < z → h.g m z =
    b z - h.v m * z * Pair.fz r m z / (2 * (r.q m : ℂ))

end Column

namespace Mode

open scoped BoundedContinuousFunction

/-- Seam root profiles supported on the bands. -/
def slots (r : Radial) (m : ℝ) : Submodule ℂ (ℝ →ᵇ ℂ) where
  carrier := {b | ∀ z, r.f m z = 0 → b z = 0}
  zero_mem' := fun _ _ => rfl
  add_mem' := fun ha hb z hz => by
    rw [BoundedContinuousFunction.add_apply, ha z hz, hb z hz, add_zero]
  smul_mem' := fun a _ hb z hz => by
    rw [BoundedContinuousFunction.smul_apply, hb z hz, smul_zero]

/-- One side of a frozen station and a frequency for the test. -/
structure Setup where
  p : Pair
  i : Bool
  lam : ℂ
  lo : ℝ
  hi : ℝ
  valid : p.Valid
  live : p.Live
  right : 0 ≤ lam.re
  lo_lt : lo < -4
  m_lt : p.m i < hi
  hi_le : hi ≤ p.Y - p.c (!i)

namespace Setup
variable (s : Setup)

def I : Set ℝ := Ioo s.lo s.hi

def r : Radial := s.p.rad s.i
def c : ℝ := s.p.c s.i
def m : ℝ := s.p.m s.i

abbrev Controls := (ℂ × ℂ) × ↥(slots s.r s.m)
abbrev Readings := C(Icc (-4) s.m, ℂ × ℂ) × ℂ

structure Response {X : Type} [Zero X]
    (x : X) (u : s.Controls) (r₀ : s.Readings) (h : Column) : Prop where
  weak : h.Weak s.r s.lam s.I s.c s.m
  injected : h.Injected s.r s.m u.2.val
  interval : ∀ y, r₀.1 y = (h.v y, h.w y)
  center : r₀.2 = h.u (-4)
  pure : u = 0 → h.Vanish s.m
  detect : (∀ y ∈ s.I, h.Vanish y) → x = 0 ∧ u.1 = 0

end Setup

structure Rig (s : Setup) (X : Type) [NormedAddCommGroup X] [NormedSpace ℂ X] where
  update : X × s.Controls →L[ℂ] X
  readout : X × s.Controls →L[ℂ] s.Readings
  compact : IsCompactOperator (fun x => update (x,0))
  compact_readout : IsCompactOperator readout
  response : ∀ x u, update (x,u) = x →
    ∃ h, s.Response x u (readout (x,u)) h

structure FullRank {s : Setup} {X : Type} [NormedAddCommGroup X]
    [NormedSpace ℂ X] (R : Rig s X) : Prop where
  pure : KernelTest s.r s.c (s.p.ehi s.i) s.lam →
    ∀ y, ∃ x, x - R.update (x,0) = y
  controlled : ∀ D : Submodule ℂ s.Controls, Dense (D : Set s.Controls) →
    ∀ y, ∃ u ∈ D, ∃ x, x - R.update (x,u) = y

/-- Surjectivity. With a passing kernel test, no controls
are needed; in any case a dense linear subspace suffices. -/
class Testing : Prop where
  rank {s : Setup} {X : Type} [NormedAddCommGroup X] [NormedSpace ℂ X]
    [CompleteSpace X] (R : Rig s X) : FullRank R

end Mode

end
end

end OAI.MathematicalPhysics.VacuumCollapse.SmoothBranching.PRS.Seam
