module

public import OAI.MathematicalPhysics.VacuumCollapse.StableAttractors.Aug.Host
public import OAI.MathematicalPhysics.VacuumCollapse.StableAttractors.Source.Config.SecondReady
public import OAI.MathematicalPhysics.VacuumCollapse.StableAttractors.JEq
import OAI.MathematicalPhysics.VacuumCollapse.StableAttractors.Aug.Play.Contact -- internal
import OAI.MathematicalPhysics.VacuumCollapse.StableAttractors.SecondAugMeasures -- internal
import OAI.MathematicalPhysics.VacuumCollapse.StableAttractors.Source.VelocityAPI -- internal
import OAI.MathematicalPhysics.VacuumCollapse.StableAttractors.CalcDirections

-- internal

/-!
# Variations that leave slot variables fixed

With slots fixed there is no chart correction in the linearized field.
If the variation vanishes along the ray and feed varies only by a force,
the cusp is unchanged too. If in addition the field jets don't change there,
the zero slot variation actually solves the linearized slot equation.
-/

public section
noncomputable section

namespace OAI.MathematicalPhysics.VacuumCollapse.StableAttractors.Aug.Play

set_option autoImplicit false

open ER

variable {c : Source.Config} (p : Play c)

-- begin internal

private lemma path_fixed {z : Run c ℝ} (hs : z.slots = 0) (t : ℝ) :
    p.path + t • z = (p.g + t • z.g, p.slots) := by
  refine Prod.ext rfl ?_
  change p.slots + t • z.slots = p.slots
  rw [hs, smul_zero, add_zero]

private lemma feed_force (f : TenF) (t : ℝ) :
    p.feed + t • Feed.ofForce f =
      (p.feed.speed, p.profile, p.force + t • f) := by
  change (p.feed.speed, p.profile, p.force) + _ = _
  simp only [Feed.ofForce, Prod.smul_mk, Prod.mk_add_mk, smul_zero, add_zero]

-- end internal

lemma linG_fixed {z : Run c ℝ} (hs : z.slots = 0) (x : X 4) :
    p.linG z x = z.g (p.phi x) := /-impl-/ by
  unfold linG lin
  simp only [p.path_fixed hs]
  exact (hasDerivAt_affine (p.G x) (z.g (p.phi x)) 0).deriv

lemma linCusp_fixed (f : TenF) {z : Run c ℝ} (hs : z.slots = 0)
    {x : X 4} (h : z.g (p.ray (x 0)) = 0) :
    p.linCusp (.ofForce f) z x = 0 := /-impl-/ by
  unfold linCusp lin
  simp only [p.feed_force, p.path_fixed hs]
  change deriv (fun t : ℝ => Source.cusp
    (p.g (p.ray (x 0)) + t • z.g (p.ray (x 0))) (p.slots _) p.rates p.L
    (fun _ => p.profile) _ _) 0 = _
  simp only [h, smul_zero, deriv_const']

lemma linTail_fixed (f : TenF) {z : Run c ℝ} (hs : z.slots = 0)
    {x : X 4} (h : z.g (p.ray (x 0)) = 0) :
    p.linTail (.ofForce f) z x = z.g (p.phi x) := /-impl-/ by
  rw [linTail, Pi.sub_apply, linG_fixed p hs, linCusp_fixed p _ hs h, sub_zero]

variable {p}

lemma Host.linVelocity_zero [c.Ready] (hp : p.Host) {t : ℝ} {u : TenF}
    (hu : JEq (p.ray t) c.W u (fun _ => 0)) (f : TenF) :
    p.linVelocity (.ofForce f) (u, 0) t = 0 := /-impl-/ by
  rw [← event_ray] at hu
  change Source.linVelocity p.par.base p.g u p.rates 0 t (p.slots t) 0 = 0
  rw [Source.linVelocity_eq (hp.usable t) (hu.left.lower c.arity_one_W),
    hu.tape (le_self_add.trans c.arity_one_W), tape_zero]
  exact ContinuousLinearMap.map_zero _

end OAI.MathematicalPhysics.VacuumCollapse.StableAttractors.Aug.Play
