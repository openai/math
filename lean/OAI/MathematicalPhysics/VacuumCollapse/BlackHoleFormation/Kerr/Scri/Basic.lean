module

public import OAI.MathematicalPhysics.VacuumCollapse.SmoothBranching.FastInstances.FastInstances
public import OAI.MathematicalPhysics.VacuumCollapse.BlackHoleFormation.Kerr.Coords
public import OAI.MathematicalPhysics.VacuumCollapse.SmoothBranching.ManODEDefs
public import Mathlib.LinearAlgebra.Matrix.NonsingularInverse

/-!
# Regularity at null infinity

* `Co`: the conormal-to-high-regularity property used for the terminal ray ODE
  and intrinsic arrivals near the zero-depth surface (`x = 0`).
* `Air`: regularity and nondegeneracy needed along this surface.
* `fly`, `toFace`: boundary generator flow and labels.

Here `g` refers to the **rescaled** metric, `C¹` on ambient neighborhoods of
the points in question. Lorentz signature, temporality, etc. are imposed by
clients as needed.
-/

@[expose] public section

namespace OAI.MathematicalPhysics.VacuumCollapse.BlackHoleFormation.Kerr.Scri

set_option autoImplicit false

noncomputable section
open SmoothBranching
open scoped Extensions.Matrix

open Set
open scoped Matrix Matrix.Norms.Elementwise
open scoped SmoothBranching.FastInstances SmoothBranching.FastInstances.Elementwise SmoothBranching.FastInstances.Normed
sb_fix_matrix

/-- Canonical order-1 reflection extension from the interior. -/
def extend (g : V 4 → Mat 4 4) (z : V 4) : Mat 4 4 :=
  if 0 < x z then g z
  else if x z = 0 then Filter.limUnder (nhdsWithin z {w | 0 < x w}) g
  else (3 : ℝ) • g (polar (z 0) (-x z) (ang z))
    - (2 : ℝ) • g (polar (z 0) (-2 * x z) (ang z))

lemma extend_pos {z : V 4} (g : V 4 → Mat 4 4) (hz : 0 < x z) : extend g z = g z :=
  ite_eq_left hz

/-- First jet as a function of Cartesian coordinates. -/
def gw (g : V 4 → Mat 4 4) (z : V 4) := (g z, fderiv ℝ g z)

/-- Blow-down from power coordinates `(t,n,y)`: y ↦ y^M for the depth.
Both signs y included, reaching only nonnegative depth for M even. -/
def projects (M : ℕ) (a : ℝ × V 3 × ℝ) : V 4 :=
  polar a.1 (a.2.2 ^ M) (dir a.2.1)

/-- Parameter domain. -/
def OK (M : ℕ) (a : ℝ × V 3 × ℝ) : Prop :=
  a.2.1 ≠ 0 ∧ a.2.2 ^ M < 2

/-- Regularity on the ambient neighborhood (both signs x), and in power coordinates
(high regularity; only x ≥ 0 for M even). M is separately assumed positive even. -/
structure Co (k M : ℕ) (g : V 4 → Mat 4 4) (z : V 4) : Prop where
  base : ContDiffAt ℝ 1 g z
  power (a) : OK M a → projects M a = z →
    ContDiffAt ℝ k (gw g ∘ projects M) a

/-- Conformal gradient of x. -/
def normal (g : V 4 → Mat 4 4) (z : V 4) : V 4 :=
  (g z)⁻¹ *ᵥ (fun i => pd i x z)

/-- Gradient normalized to coordinate time. -/
def gen (g : V 4 → Mat 4 4) (z : V 4) : V 4 :=
  (normal g z 0)⁻¹ • normal g z

structure Air (k M : ℕ) (g : V 4 → Mat 4 4) (J : Set ℝ) : Prop where
  order : 1 ≤ k
  pos : 0 < M
  even : Even M
  interval : J.OrdConnected
  smooth {z : V 4} : z 0 ∈ J → x z = 0 → Co k M g z
  det {z : V 4} : z 0 ∈ J → x z = 0 → (g z).det ≠ 0
  forward {z : V 4} : z 0 ∈ J → x z = 0 → 0 < normal g z 0
  null {z : V 4} : z 0 ∈ J → x z = 0 → fderiv ℝ x z (normal g z) = 0

/-- Angular ODE in ambient coordinates on the sphere. -/
def wind (g : V 4 → Mat 4 4) (p : ℝ × V 3) : V 3 :=
  let z := polar p.1 0 (dir p.2)
  rad p.2 • fderiv ℝ ang z (gen g z)

/-- Angle at time t on the generator labeled by n at time s.
Preserves radius; defined for n ≠ 0 up to the given times under `Air`. -/
def fly (g : V 4 → Mat 4 4) (s t : ℝ) (n : V 3) : V 3 :=
  (odeC (wind g)).flow s n t

/-- Point at time t on the generator labeled by dir n at time s. -/
def toFace (g : V 4 → Mat 4 4) (s t : ℝ) (n : V 3) : V 4 :=
  polar t 0 (fly g s t (dir n))

end

end OAI.MathematicalPhysics.VacuumCollapse.BlackHoleFormation.Kerr.Scri
