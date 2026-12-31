module

public import OAI.MathematicalPhysics.VacuumCollapse.BlackHoleFormation.Backdrop.Base
public import OAI.MathematicalPhysics.VacuumCollapse.BlackHoleFormation.PhysicalTrappedSphere
public import OAI.MathematicalPhysics.VacuumCollapse.SmoothBranching.EmitterCurvatureDefs

/-!
# Other geometry of the late cylinder

Bound on the Kretschmann scalar in scale-one coordinates and existence
of trapped spheres at fixed depth. To ease varying the domain, the
trapping result uses an arbitrary realization agreeing locally.
-/

namespace OAI.MathematicalPhysics.VacuumCollapse.BlackHoleFormation.Kerr

set_option autoImplicit false
@[expose] public section
noncomputable section

open SmoothBranching

open Filter Topology

def trapX : ℝ := 0.5000003

def trapSphere (t : ℝ) (n : sph 2) : V 4 :=
  polar t trapX (sph.incl n)

@[simp] lemma trapSphere_zero (t : ℝ) (n : sph 2) : trapSphere t n 0 = t := rfl

private lemma unit (n : sph 2) : rad (sph.incl n) = 1 := by
  rw [rad, sph.incl, n.property, Real.sqrt_one]

@[simp] lemma x_trapSphere (t : ℝ) (n : sph 2) : x (trapSphere t n) = trapX :=
  x_polar _ (by norm_num [trapX]) (unit _)

@[simp] lemma ang_trapSphere (t : ℝ) (n : sph 2) :
    ang (trapSphere t n) = sph.incl n :=
  ang_polar _ (by norm_num [trapX]) (unit _)

class InteriorAPI : Prop where
  kretsch : ∃ C > 0, ∀ᶠ d in Backdrop.general, ∀ z ∈ Cylinder,
    |Coord.K (physical d.g) z| ≤ C
  trap : ∀ᶠ d in Backdrop.general, ∀ {t a : ℝ} {g : Lor (flat 4)} {U : Set (V 4)},
    -0.01 < t → 0 < a →
    (∀ n, trapSphere t n ∈ U) →
    (∀ n, (fun z : V 4 => g.mat z) =ᶠ[𝓝 (trapSphere t n)] a • physical d.g) →
    (∀ n v, g.causal (trapSphere t n) v → 0 ≤ v 0) →
    TrappedSphere g U (trapSphere t)

end
end

end OAI.MathematicalPhysics.VacuumCollapse.BlackHoleFormation.Kerr
