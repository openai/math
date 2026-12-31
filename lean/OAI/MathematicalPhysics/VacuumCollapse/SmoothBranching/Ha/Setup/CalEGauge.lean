module

public import OAI.MathematicalPhysics.VacuumCollapse.SmoothBranching.Ha.Eq
public import OAI.MathematicalPhysics.VacuumCollapse.SmoothBranching.MergerBase
public import OAI.MathematicalPhysics.VacuumCollapse.SmoothBranching.Ha.Cuff
public import OAI.MathematicalPhysics.VacuumCollapse.SmoothBranching.Ha.Sensor
public import OAI.MathematicalPhysics.VacuumCollapse.SmoothBranching.EAlg.Reduced.ReducedAPI
import OAI.MathematicalPhysics.VacuumCollapse.SmoothBranching.Ha.Wiring

/-!
# Expanding chamber off cable support

For the splice and gate arguments, we use the gauge and reduced equations
in chamber metric variables, with settings just those of the setup.
Here we relate these to the normalized equations in feedback variables;
we're away from senders, so there's no actual feedback contribution at the
point in question.
-/

namespace OAI.MathematicalPhysics.VacuumCollapse.SmoothBranching.Ha.Setup

set_option autoImplicit false

public section
noncomputable section

open scoped VacuumCollapse.Extensions.Matrix

open Filter EAlg WJ
open scoped Matrix Matrix.Norms.Elementwise Topology FastInstances FastInstances.Elementwise

sb_fix_matrix

variable {s : Setup} (ξ : Slots ℝ) {u : Ground (Ten ℝ)} {x : V 4}

theorem expand_env (u : Ground (Ten ℝ)) (hx : sp x ∈ cube) (hs : x ∉ s.senders) :
    ((s.expand ξ).env u).uncurry =ᶠ[𝓝 x]
      Reduced.params s.localS.uncurry (seam .e) 0 0 := by
  have h : x ∉ (s.expand ξ).senders := by rwa [expand_senders]
  refine (orthodox.env_outside u hx h).trans (.of_forall fun y => ?_)
  let d := (s.expand ξ).paint.dell
  have e : grad (seam .e) = d.uncurry := funext fun z => grad_seam _ _
  rw [Reduced.params, zero_mul, e, ← Ground.uncurry_j1, ← Ground.uncurry_j1]
  rfl

theorem expanding_met (u : Ground (Ten ℝ)) :
    expanding 0 (met u) = fun x => mat (Reduced.phys (seam .e x) (u.uncurry x)) := by
  funext x
  simp [expanding, met, stamp, Reduced.mat_phys, seam, Cyl.scaleLog, Cyl.Ch.sgn]

variable [Reduced.ReducedAPI]

theorem expand_C (hx : sp x ∈ cube) (hs : x ∉ s.senders)
    (hu : DifferentiableAt ℝ u.uncurry x) (hg : Reduced.Good (u.uncurry x)) :
    ((s.expand ξ).C u).uncurry x =
      PDE.Ein.C s.localS.uncurry (expanding 0 (met u)) x := by
  change Reduced.C (((s.expand ξ).env u).uncurry x, u.j1.uncurry x) = _
  rw [(expand_env ξ u hx hs).eq_of_nhds, Ground.uncurry_j1, expanding_met]
  exact Reduced.C_phys rfl rfl ((seam_cd _).differentiableAt one_ne_zero) hu hg

theorem expand_F (hx : sp x ∈ cube) (hs : x ∉ s.senders)
    (hu : ContDiffAt ℝ 2 u.uncurry x) (hg : Reduced.Good (u.uncurry x))
    (hf : ((s.expand ξ).F u).uncurry x = 0) :
    PDE.Ein.F s.localS.uncurry (expanding 0 (met u)) x = 0 := by
  change Reduced.form.resid (((s.expand ξ).env u).uncurry x, u.j2.uncurry x) = 0 at hf
  rw [Ground.uncurry_j2] at hf
  rw [expanding_met, ← PDE.Ein.FΛ_zero]
  rw [← mat_ten_of_isSymm
      (PDE.Ein.FΛ_symm _ _ (Eventually.of_forall fun _ => isSymm_mat _)),
    Reduced.ten_FΛ (expand_env ξ u hx hs).eq_of_nhds (seam_cd _) hu hg,
    hf, Matrix.mulVec_zero, smul_zero, map_zero]

end
end

end OAI.MathematicalPhysics.VacuumCollapse.SmoothBranching.Ha.Setup
