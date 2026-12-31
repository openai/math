module

public import OAI.MathematicalPhysics.VacuumCollapse.SmoothBranching.PRS.Pair.BlocksShooterPair

/-!
# Radial interior kernel test for the paired caps

PRS I.D. This file specifies an implication (`ColumnsGood`) required of
the spectral test predicate `Pair.Test`. Only angular cutoff 0 is used
here. It should imply that there is no metric perturbation (in the
constrained system) over the interior of a side, in EF gauge,
with regular-center pure gauge metric columns and zero horizon output.
Everything is at one complex frequency.

Use the normalization of `Pair.rad`. Perturbations in this file are
at **fixed** y (not fitted to the horizon); in the test, y ranges
over [−4, c), with c the horizon. Radius r=exp(−s)/R, radial null
K=∂s+q∂y, k=−∂y q, l=∂y log r, P=−K log r.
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

/-- EF perturbation coefficients at mode exp(−λs).
For the metric, u=δlog r and v=δq. -/
structure Column where
  u : ℝ → ℂ
  v : ℝ → ℂ
  /-- δk -/
  w : ℝ → ℂ
  /-- δl -/
  d : ℝ → ℂ
  /-- δP -/
  p : ℝ → ℂ
  /-- δf (brightness square root), for z positive -/
  g : ℝ → ℝ → ℂ

namespace Column

variable (h : Column) (r : Radial) (lam : ℂ)

/-- R² times perturbation of moment j. -/
def moment (j : ℤ) (y : ℝ) : ℂ :=
  (r.R y : ℂ) ^ 2 * ∫ z in Ioi (0:ℝ),
    2 * (r.f y z : ℂ) * h.g y z * (z : ℂ) ^ j / z

def D (y : ℝ) : ℂ := h.moment r (-2) y - 2*h.u y * r.D y

def C (y : ℝ) : ℂ := h.moment r 0 y - 2*h.u y * r.C y

def U (y : ℝ) : ℂ := h.moment r 2 y - 2*h.u y * r.U y

def A (y : ℝ) : ℂ := 2*h.d y * r.P y + 2*(r.l y : ℂ) * h.p y

/-- δ(∂y P) by radial equation. -/
def B (y : ℝ) : ℂ := -h.A r y - h.C r y / 2

/-- Radial equations. -/
structure Rows (y : ℝ) : Prop where
  du : HasDerivAt h.u (h.d y) y
  dv : HasDerivAt h.v (-h.w y) y
  dw : HasDerivAt h.w (3*h.A r y + 3*h.C r y) y
  dd : HasDerivAt h.d (2*(r.l y : ℂ) * h.d y - h.D r y) y
  dp : HasDerivAt h.p (h.B r y) y

/-- Radial equations and kinetic transport. -/
structure Along (y : ℝ) : Prop extends h.Rows r y where
  transport : ∀ z : ℝ, 0 < z →
    fderiv ℝ (Function.uncurry h.g) (y,z) (z^2/2 + r.q y, -r.k y * z) =
      (1+lam)*h.g y z - h.v y * Pair.fy r y z + h.w y * z * Pair.fz r y z

/-- K log r = −P, K l = kl − ∂y P, K P = −kP − P² + U/4. -/
structure Balances (y : ℝ) : Prop where
  rEq : -lam*h.u y + r.q y * h.d y + h.v y * r.l y = -h.p y
  lEq : -lam*h.d y + r.q y * deriv h.d y + h.v y * deriv r.l y =
    h.w y * r.l y + r.k y * h.d y - h.B r y
  PEq : -lam*h.p y + r.q y * h.B r y + h.v y * deriv r.P y =
    -h.w y * r.P y - r.k y * h.p y - 2*(r.P y : ℂ) * h.p y + h.U r y / 4

structure Regular (y : ℝ) : Prop where
  u : ContDiffAt ℝ 1 h.u y
  v : ContDiffAt ℝ 1 h.v y
  w : ContDiffAt ℝ 1 h.w y
  d : ContDiffAt ℝ 1 h.d y
  p : ContDiffAt ℝ 1 h.p y
  g : ∀ z, 0 < z → ContDiffAt ℝ 1 (Function.uncurry h.g) (y,z)

/-- Pure-gauge metric data for gauge vector (a,b) at y=−4 (Minkowski collar).
Here d=u', w=−v'. -/
def Core : Prop :=
  ∃ a b : ℂ, h.u (-4) = -a + b/4 ∧
    h.v (-4) = (lam+3)*b + 8*lam*a ∧
    h.d (-4) = b/16 + lam*a/4 ∧
    -h.w (-4) = -b + (lam-3)*lam*a

structure ZeroAt (c : ℝ) : Prop where
  u : Tendsto h.u (𝓝[<] c) (𝓝 0)
  v : Tendsto h.v (𝓝[<] c) (𝓝 0)
  w : Tendsto h.w (𝓝[<] c) (𝓝 0)
  d : Tendsto h.d (𝓝[<] c) (𝓝 0)
  p : Tendsto h.p (𝓝[<] c) (𝓝 0)
  g : ∀ z, 0 < z →
    Tendsto (Function.uncurry h.g) ((𝓝[<] c) ×ˢ (𝓝 z)) (𝓝 0)

/-- Homogeneous solution and conditions on the interior. -/
structure Kernel (c ehi : ℝ) : Prop where
  along : ∀ y ∈ Ico (-4) c, h.Along r lam y
  balances : ∀ y ∈ Ico (-4) c, h.Balances r lam y
  regular : ∀ y ∈ Ico (-4) c, h.Regular y
  band : ∀ y ∈ Ico (-4) c, ∀ z, 0 < z → h.g y z ≠ 0 →
    Radial.energy (r.q y) z ∈ Ioo (Real.sqrt 3) ehi
  core : h.Core lam
  horizon : h.ZeroAt c

end Column

def KernelTest (r : Radial) (c ehi : ℝ) (lam : ℂ) : Prop :=
  ∀ h : Column, h.Kernel r lam c ehi →
    ∀ y ∈ Ico (-4) c, h.u y = 0 ∧ h.v y = 0

/-- What a passing radial test guarantees for the caps. -/
def ColumnsGood (test : Pair.Test) : Prop :=
  ∀ p : Pair, p.Valid → p.Live → ∀ (i : Bool) (lam : ℂ), 0 ≤ lam.re →
    test (p.half i) 0 lam →
    KernelTest (p.rad i) (p.c i) (p.ehi i) lam

end
end

end OAI.MathematicalPhysics.VacuumCollapse.SmoothBranching.PRS.Seam
