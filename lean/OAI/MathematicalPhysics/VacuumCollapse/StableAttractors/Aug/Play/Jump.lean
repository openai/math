module
public import OAI.MathematicalPhysics.VacuumCollapse.StableAttractors.Aug.Play
import OAI.MathematicalPhysics.VacuumCollapse.StableAttractors.Source.PoseAPI
import OAI.MathematicalPhysics.VacuumCollapse.StableAttractors.CalcPD
import Mathlib.Analysis.Calculus.Deriv.Prod
import OAI.MathematicalPhysics.VacuumCollapse.StableAttractors.CalcDirections

/-!
# Differentiating the moving chart

Pointwise chart variation and its contribution to metric composition.
-/

namespace OAI.MathematicalPhysics.VacuumCollapse.StableAttractors.Aug.Play

set_option autoImplicit false
public section
noncomputable section

open Extensions
open Source (Config)
variable {c : Config} {p : Play c}

/-- Chart displacement in Eulerian components. -/
@[expose] def displace (p : Play c) (x : Run c ℝ) (z : X 4) : X 4 :=
  X.cons 0 (fderiv ℝ (Function.uncurry Source.Pose.fwd) (p.pose (z 0), X.tail z)
    ((x.slots (z 0)).1.1, 0))

theorem dphi_of_pose {x : Run c ℝ} {z : X 4} {q : ℝ → Play c}
    (hp : (p.pose (z 0)).Valid)
    (hq : HasDerivAt (fun t => (q t).pose (z 0)) ((x.slots (z 0)).1.1) 0)
    (he : (q 0).pose (z 0) = p.pose (z 0)) :
    HasDerivAt (fun t => (q t).phi z) (p.displace x z) 0 :=
  (hasDerivAt_const ..).xcons (((hp.smooth_fwd _).diff le_top).along_path
    (hq.prodMk (hasDerivAt_const ..)) (Prod.ext he rfl))

theorem dphi (u : Feed ℝ) (x : Run c ℝ) {z : X 4} (hp : (p.pose (z 0)).Valid) :
    HasDerivAt
      (fun t : ℝ => (p.withVars (p.feed + t • u) (p.path + t • x)).phi z)
      (p.displace x z) 0 :=
  dphi_of_pose hp (hasDerivAt_affine ..) (by simp [withVars])

theorem linPhi_eq (x : Run c ℝ) {z : X 4} (hp : (p.pose (z 0)).Valid) :
    p.linPhi x z = p.displace x z :=
  (dphi 0 x hp).deriv

theorem dG_affine (u : Feed ℝ) {x : Run c ℝ} {z : X 4}
    (hp : (p.pose (z 0)).Valid)
    (hg : DifferentiableAt ℝ p.g (p.phi z))
    (hx : DifferentiableAt ℝ x.g (p.phi z)) :
    HasDerivAt (fun t : ℝ => (p.withVars (p.feed + t • u) (p.path + t • x)).G z)
      (x.g (p.phi z) + fderiv ℝ p.g (p.phi z) (p.displace x z)) 0 := by
  let v (t : ℝ) := (p.withVars (p.feed + t • u) (p.path + t • x)).phi z
  have hv : HasDerivAt v _ 0 := dphi u x hp
  have h : v 0 = p.phi z := by simp [v, withVars]
  have q := (hg.along_path hv h).add ((hasDerivAt_id' (0 : ℝ)).smul (hx.along_path hv h))
  rw [add_comm (x.g _)]
  simpa only [h, zero_smul, one_smul, zero_add] using! q

theorem linG_eq {x : Run c ℝ} {z : X 4}
    (hp : (p.pose (z 0)).Valid)
    (hg : DifferentiableAt ℝ p.g (p.phi z))
    (hx : DifferentiableAt ℝ x.g (p.phi z)) :
    p.linG x z = x.g (p.phi z) + fderiv ℝ p.g (p.phi z) (p.displace x z) :=
  (dG_affine 0 hp hg hx).deriv

end
end

end OAI.MathematicalPhysics.VacuumCollapse.StableAttractors.Aug.Play
