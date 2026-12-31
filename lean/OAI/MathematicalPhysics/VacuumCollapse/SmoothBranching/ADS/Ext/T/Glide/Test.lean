module

public import OAI.MathematicalPhysics.VacuumCollapse.SmoothBranching.ADS.Ext.TGlideLoop
public import OAI.MathematicalPhysics.VacuumCollapse.SmoothBranching.ADS.Ext.J.JPlane

/-!
# Newton loops

Contract for the limiting problem in ADS `tglide`. Each of the five
annuli has a family of Newton solutions, CCW loops close to the unit
circle. Use energy as family parameter. Normalize period to 2π, i.e.
the time here is the affine circuit parameter; z'=ℓ w, w'=-ℓ ∇V.

* `Orbit.Solves`: one orbit and width.
* `Family.Runs`: a family near θ=0 and the central energy.
* `Loop.Valid`: these exist, with extra conditions for private and
  main gliders.

A pivot test is included (linearization on the half-circuit between
the equatorial crossings), so these solutions also come with the
tools to continue them.

A simplification for the main orbit: for the Wronskian test we can
differentiate in the satellite tuning parameters, at the central
energy (even tracking it). Thus we don't need to construct a family
continuing to the inner circles in the presence of both satellites.
-/

namespace OAI.MathematicalPhysics.VacuumCollapse.SmoothBranching.ADS.Ext.T.Glide

set_option autoImplicit false

@[expose] public section
noncomputable section
section
namespace Test

open Filter Topology
open scoped ContDiff

abbrev XY := Fin 2 → ℝ

def grad (v : XY → ℝ) (z : XY) : XY :=
  fun j => fderiv ℝ v z (Pi.single j 1)

def mag (x : XY) : ℝ := Real.sqrt (dotProduct x x)
def circle (s : ℝ) : XY := ![Real.cos s, Real.sin s]
def tangent (s : ℝ) : XY := ![-Real.sin s, Real.cos s]
def reflect (x : XY) : XY := ![x 0, -x 1]

structure Orbit where
  ℓ : ℝ
  z : ℝ → XY
  w : ℝ → XY
  ρ : ℝ → ℝ

namespace Orbit

variable (o : Orbit) (v : XY → ℝ)

def normal (s : ℝ) : XY :=
  ![o.w s 1 / mag (o.w s), -o.w s 0 / mag (o.w s)]

def A (s : ℝ) : ℝ := mag (o.w s) / o.ℓ

def B (s : ℝ) : ℝ := 2 * dotProduct (grad v (o.z s)) (o.normal s)

def C (s : ℝ) : ℝ :=
  -(deriv (deriv o.A) s) / o.A s + o.B v s ^ 2 / (2 * o.A s ^ 2)

def k (s : ℝ) : ℝ := o.B v s ^ 2 / o.A s ^ 2 - o.C v s

structure Solves (E : ℝ) : Prop where
  ell_pos : 0 < o.ℓ
  w_ne (s) : o.w s ≠ 0
  ρ_pos (s) : 0 < o.ρ s
  z_periodic : Function.Periodic o.z (2 * Real.pi)
  w_periodic : Function.Periodic o.w (2 * Real.pi)
  ρ_periodic : Function.Periodic o.ρ (2 * Real.pi)
  z_rev (s) : o.z (-s) = reflect (o.z s)
  w_rev (s) : o.w (-s) = -reflect (o.w s)
  ρ_even : Function.Even o.ρ
  z_eq (s) : HasDerivAt o.z (o.ℓ • o.w s) s
  w_eq (s) : HasDerivAt o.w (-o.ℓ • grad v (o.z s)) s
  energy : dotProduct (o.w 0) (o.w 0) / 2 + v (o.z 0) = E
  width (s) : deriv (deriv o.ρ) s + o.k v s * o.ρ s = 1 / o.ρ s ^ 3

structure Pivot : Prop where
  orbit (l : ℝ) (u w : ℝ → XY) :
    (∀ᶠ s in 𝓝ˢ (Set.Icc 0 Real.pi),
      HasDerivAt u (l • o.w s + o.ℓ • w s) s ∧
      HasDerivAt w (-l • grad v (o.z s) - o.ℓ • fderiv ℝ (grad v) (o.z s) (u s)) s) →
    dotProduct (o.w 0) (w 0) + fderiv ℝ v (o.z 0) (u 0) = 0 →
    u 0 1 = 0 → w 0 0 = 0 → u Real.pi 1 = 0 → w Real.pi 0 = 0 →
    l = 0 ∧ u 0 = 0 ∧ w 0 = 0
  width (u p : ℝ → ℝ) :
    (∀ᶠ s in 𝓝ˢ (Set.Icc 0 Real.pi),
      HasDerivAt u (p s) s ∧ HasDerivAt p (-(o.k v s + 3 / o.ρ s ^ 4) * u s) s) →
    p 0 = 0 → p Real.pi = 0 → u 0 = 0

end Orbit

/-! The half-circuit torque test at Newton scale. -/

namespace Torque

variable (p : J.Model) (c : ℝ)

def shift (s : ℝ) : ℝ := -2/5 + p.W s - p.W c

def radial (s : ℝ) : ℝ := p.ρ c * p.ρ s * Real.sin (p.ψ s - p.ψ c)
def axial (s : ℝ) : ℝ :=
  p.ξ s * deriv (radial p c) s - deriv p.ξ s * radial p c s

def area (s : ℝ) : ℝ := p.ξ s * axial p c s - shift p c s * radial p c s

def x (s : ℝ) : ℝ := radial p c s + p.ξ s / 5
def y (s : ℝ) : ℝ := axial p c s + shift p c s / 5
def z (s : ℝ) : ℝ := p.A s * y p c s

def torque (s : ℝ) : ℝ :=
  x p c s * deriv (z p c) s - z p c s * deriv (x p c) s +
    p.B s / (2 * p.A s) * (x p c s ^ 2 + z p c s ^ 2)

def Good : Prop :=
  ∀ s, |s - c| ≤ Real.pi / 2 → 1/100 < area p c s ∧ torque p c s < -(1/100)

end Torque

/-! ## The family and the full requirements -/

structure Family where
  E : XY → ℝ
  path : XY → ℝ → Orbit

def tol : ℝ := 1 / 10^10

namespace Family

variable (f : Family) (v : XY → XY → ℝ)

/-- The orbit at central energy. -/
def mid (θ : XY) : Orbit := f.path θ (f.E θ)

def dz (θ : XY) (e s : ℝ) : XY := deriv (fun x => (f.path θ x).z s) e

def model (θ : XY) (e : ℝ) : J.Model where
  A := (f.path θ e).A
  B := (f.path θ e).B (v θ)
  C := (f.path θ e).C (v θ)
  ρ := (f.path θ e).ρ
  ξ s := dotProduct (f.dz θ e s) ((f.path θ e).normal s)

structure Runs (box : Set XY) : Prop where
  E_reg : ∀ᶠ x in 𝓝 0, ContDiffAt ℝ ∞ f.E x
  runs : ∀ᶠ x in 𝓝 ((0 : XY), f.E 0),
    (f.path x.1 x.2).Solves (v x.1) x.2 ∧
    ContDiffAt ℝ ∞ (fun y : XY × ℝ => (f.path y.1 y.2).ℓ) x ∧
    ∀ s : ℝ,
      ContDiffAt ℝ ∞ (fun y : (XY × ℝ) × ℝ => (f.path y.1.1 y.1.2).z y.2) (x,s) ∧
      ContDiffAt ℝ ∞ (fun y : (XY × ℝ) × ℝ => (f.path y.1.1 y.1.2).w y.2) (x,s) ∧
      ContDiffAt ℝ ∞ (fun y : (XY × ℝ) × ℝ => (f.path y.1.1 y.1.2).ρ y.2) (x,s)
  inside (s) : (f.mid 0).z s ∈ box
  ell_close : |(f.mid 0).ℓ - 1| < tol
  z_close (s) : ‖(f.mid 0).z s - circle s‖ < tol
  w_close (s) : ‖(f.mid 0).w s - tangent s‖ < tol
  dz_close (s) : ‖f.dz 0 (f.E 0) s - circle s‖ < tol
  pivot : (f.mid 0).Pivot (v 0)
  jcond : (f.model v 0 (f.E 0)).JCond
  half : Torque.Good (f.model v 0 (f.E 0)) (Real.pi / 2)
  half' : Torque.Good (f.model v 0 (f.E 0)) (3 * Real.pi / 2)

def phi (θ : XY) (e : ℝ) : ℝ := (f.model v θ e).Φ

/-- Normalized area derivative, with respect to energy. -/
def areaD (θ : XY) (e : ℝ) : ℝ :=
  (∫ s in (0:ℝ)..(2 * Real.pi),
    f.dz θ e s 0 * deriv (f.path θ e).z s 1 -
    f.dz θ e s 1 * deriv (f.path θ e).z s 0) / (2 * Real.pi)

def wrMat (θ : XY) (e : ℝ) : Matrix (Fin 3) (Fin 3) ℝ :=
  Matrix.of fun i =>
    ![iteratedDeriv (i.val + 1) (f.phi v θ) e,
      iteratedDeriv (i.val + 1) (fun x => (f.path θ x).ℓ) e,
      iteratedDeriv i.val (f.areaD θ) e]

/-- Wronskian times the oscillator slope, at the central energy. -/
def wr (θ : XY) : ℝ :=
  (f.wrMat v θ (f.E θ)).det * deriv (f.phi v θ) (f.E θ)

def bends (θ : XY) : XY :=
  ![(f.mid θ).B (v θ) 0, (f.mid θ).B (v θ) Real.pi]

structure Private : Prop where
  convex (s) : ‖grad (v 0) ((f.mid 0).z s) - circle s‖ < tol
  rank : f.wr v 0 ≠ 0

structure Main (order : ℕ) : Prop where
  equator : f.bends v 0 = 0
  transverse : Function.Injective (fderiv ℝ (f.bends v) 0)
  slope {s : ℝ} : 0 < s → s ≤ 0.2 → (f.mid 0).w s 0 < 0

  fall : iteratedDeriv 4 (fun s => (f.mid 0).z s 0) 0 < 0
  rank : ∃ u : XY, iteratedDeriv order (fun t : ℝ => f.wr v (t • u)) 0 ≠ 0

end Family
end Test
end

namespace Loop

open Stage

/-- Newton orbit requirements. Use with `Ridge.Valid`, `Loop.Layout`. -/
class Valid [Ridge] [Loop] : Prop where
  private_loop (i : Center) : ∃ f : Test.Family,
    f.Runs (potential (.disk i)) (box (.disk i)) ∧ f.Private (potential (.disk i))
  main_loop : ∃ f : Test.Family,
    f.Runs (potential .main) (box .main) ∧ f.Main (potential .main) order

end Loop

end
end

end OAI.MathematicalPhysics.VacuumCollapse.SmoothBranching.ADS.Ext.T.Glide
