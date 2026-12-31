module
public import OAI.MathematicalPhysics.VacuumCollapse.BlackHoleFormation.Kerr.Ctx
import OAI.MathematicalPhysics.VacuumCollapse.BlackHoleFormation.Kerr.CartanOps
import OAI.MathematicalPhysics.VacuumCollapse.BlackHoleFormation.Kerr.JetCalculus

/-!
# Pointwise identities on each sheet
-/

namespace OAI.MathematicalPhysics.VacuumCollapse.BlackHoleFormation.Kerr

set_option autoImplicit false
@[expose] public section
noncomputable section

open SmoothBranching

open SmoothBranching.Ultra
open scoped SmoothBranching.FastInstances SmoothBranching.FastInstances.Normed
open SmoothBranching.CEFE

section
variable {E : Type*} [NormedAddCommGroup E] [NormedSpace ℝ E]
  {f : ℝ → E} {y : V 4} {m : E}

lemma fderiv_time_only (h : HasDerivAt f m (y 0)) (v : V 4) :
    fderiv ℝ (fun z => f (z 0)) y v = v 0 • m :=
  let π : V 4 →L[ℝ] ℝ := ContinuousLinearMap.proj 0
  DFunLike.congr_fun (h.hasFDerivAt.comp y π.hasFDerivAt).fderiv _

lemma pd_time_only (h : HasDerivAt f m (y 0)) (i : Fin 4) :
    pd i (fun z => f (z 0)) y = if 0 = i then m else 0 := by
  rw [pd, fderiv_time_only h]
  simp [Pi.single_apply, ite_smul]
end

namespace Sheet
variable {d : Drum} (s : Sheet d) [UIdx]

lemma hasDeriv_p (z : d.zone.Loc) :
    HasDerivAt s.h.p (deriv s.h.p (z.val 0)) (z.val 0) :=
  ((s.valid.cd_p z.property).differentiableAt (by simp)).hasDerivAt

lemma D_p (Z : Jet d.zone (V 4)) (z : d.zone.Loc) :
    Jet.D Z s.p z = Z z 0 • deriv s.h.p (z.val 0) := by
  rw [s.represents_p.eq_D, fderiv_time_only (s.hasDeriv_p z)]

lemma P_p (i : Fin 4) (z : d.zone.Loc) :
    Jet.P i s.p z = if 0 = i then deriv s.h.p (z.val 0) else 0 := by
  rw [← (s.represents_p.P i).eq, pd_time_only (s.hasDeriv_p z)]

lemma isWeyl [CartanAPI] (z : d.zone.Loc) : IsWeyl (s.err.w z) := by
  have eu : s.u z = s.h.u z.val := rfl
  have ep : s.p z = s.h.p (z.val 0) := rfl
  rw [s.err_w, eu, s.model_eq, ep]
  exact (CartanAPI.isWeyl (s.valid.vac z.property)).sub
    (CartanAPI.isWeyl (s.valid.frozen z.property))

end Sheet

lemma Ctx.isWeyl [CartanAPI] (c : Ctx) [UIdx] (z : c.d.zone.Loc) : IsWeyl (c.err.w z) := by
  rw [Ctx.err, Err.sub_w, Jet.run_sub]
  exact (c.s.isWeyl z).sub (c.s'.isWeyl z)

end
end

end OAI.MathematicalPhysics.VacuumCollapse.BlackHoleFormation.Kerr
