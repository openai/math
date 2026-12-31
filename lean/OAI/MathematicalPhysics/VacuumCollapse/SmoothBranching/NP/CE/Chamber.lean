module

public import OAI.MathematicalPhysics.VacuumCollapse.SmoothBranching.NP.CE.API

/-! # Conormal geometry and scaling -/

namespace OAI.MathematicalPhysics.VacuumCollapse.SmoothBranching.NP.CE.Chamber

open scoped VacuumCollapse.Extensions.Matrix

set_option autoImplicit false
sb_fix_matrix

@[expose] public section
noncomputable section

open Ultra Set Filter
open scoped Topology ContDiff Matrix Matrix.Norms.Elementwise
open scoped FastInstances FastInstances.Elementwise FastInstances.Normed

open SmoothBranching.Extensions
variable (c : Chamber) {x : V 4}

lemma sign_sq : c.sign ^ 2 = 1 := by cases c <;> norm_num [sign]

lemma sign_ne : c.sign ≠ 0 := by cases c <;> simp [sign]

lemma vertex_time (x : V 4) : vertex.time x = x 0 := sub_zero _

lemma vertex_depth (x : V 4) : vertex.depth x = x 0 := by rw [depth, vertex_time, sign, one_mul]

lemma tail_time (a : ℝ) (x : V 4) : (tail a).time x = -gap x := by rw [gap, neg_sub]; rfl

lemma tail_depth (a : ℝ) (x : V 4) : (tail a).depth x = gap x := by
  rw [depth, tail_time, sign, neg_mul_neg, one_mul]

lemma continuous_time : Continuous c.time := by
  cases c with
  | vertex => simpa only [funext vertex_time] using continuous_apply 0
  | tail a => rw [funext (tail_time a)]; exact continuous_gap.neg

lemma time_smul {d : ℝ} (hd : 0 ≤ d) (x : V 4) : c.time (d • x) = d * c.time x := by
  cases c
  · rw [vertex_time, vertex_time]; rfl
  · rw [tail_time, tail_time, gap_smul hd, mul_neg]

lemma depth_smul {d : ℝ} (hd : 0 ≤ d) (x : V 4) : c.depth (d • x) = d * c.depth x := by
  rw [depth, depth, time_smul _ hd, mul_left_comm]

lemma continuous_edge : Continuous c.edge :=
  (continuous_apply 0).sub (continuous_const.mul (continuous_rad.comp continuous_sp))

lemma edge_smul {d : ℝ} (hd : 0 ≤ d) (x : V 4) : c.edge (d • x) = d * c.edge x := by
  rw [edge, edge, sp_smul, rad_smul, abs_of_nonneg hd, mul_sub,
    mul_left_comm c.sign d]; rfl

lemma cd_edge (hx : sp x ≠ 0) : ContDiffAt ℝ ∞ c.edge x :=
  (by fun_prop : ContDiffAt ℝ ∞ (fun y => y 0) x).sub
    (contDiffAt_const.mul (contDiffAt_rad_sp hx))

lemma diff_edge (hx : sp x ≠ 0) : DifferentiableAt ℝ c.edge x :=
  (c.cd_edge hx).differentiableAt (by simp)

lemma grad_edge (hx : sp x ≠ 0) :
    grad c.edge x = Pi.single 0 1 - c.sign • tx 0 (dir (sp x)) := by
  unfold edge
  rw [grad_sub (by fun_prop) ((differentiableAt_rad_sp hx).const_mul _),
    grad_const_mul, grad_rad_sp hx, grad_proj]

lemma pd_edge (hx : sp x ≠ 0) : grad c.edge x 0 = 1 := by
  rw [grad_edge _ hx]; simp

variable {c}

lemma time_ne (hx : sp x ≠ 0) (he : c.edge x = 0) : x 0 ≠ 0 := by
  rw [show x 0 = _ from sub_eq_zero.mp he]
  exact mul_ne_zero c.sign_ne (rad_pos_iff.mpr hx).ne'

lemma eta_grad (hx : sp x ≠ 0) (he : c.edge x = 0) :
    eta 4 *ᵥ x = - x 0 • grad c.edge x := by
  funext i
  refine Fin.cases ?_ (fun j => ?_) i
  · simp [eta_mulVec_apply, pd_edge c hx]
  · have e : x j.succ = rad (sp x) * dir (sp x) j :=
      (congrFun (rad_smul_dir (sp x)) j).symm
    simp [eta_mulVec_apply, grad_edge c hx, sub_eq_zero.mp he]
    rw [e]
    linear_combination -rad (sp x) * dir (sp x) j * c.sign_sq

def project (c : Chamber) (x : V 4) : V 4 :=
  x - c.edge x • Pi.single 0 1

lemma project_eq (he : c.edge x = 0) : c.project x = x := by simp [project, he]

lemma edge_project (c : Chamber) (x : V 4) : c.edge (c.project x) = 0 := by
  have h : sp (c.project x) = sp x := by funext i; simp [sp, project]
  rw [edge, h]; simp [project, edge]

lemma grad_of_zero {f : V 4 → ℝ} (hx : sp x ≠ 0) (he : c.edge x = 0)
    (hf : DifferentiableAt ℝ f x) (h : ∀ᶠ y in 𝓝 x, c.edge y = 0 → f y = 0) :
    grad f x = pd 0 f x • grad c.edge x := by
  have hs : DifferentiableAt ℝ (fun y => c.edge y • (Pi.single 0 1 : V 4)) x :=
    (c.diff_edge hx).smul (differentiableAt_const (Pi.single 0 1 : V 4))
  have hp : DifferentiableAt ℝ c.project x := differentiableAt_id.sub hs
  have hz : f ∘ c.project =ᶠ[𝓝 x] fun _ => 0 :=
    (hp.continuousAt.eventually (by rw [project_eq he]; exact h :
      ∀ᶠ y in 𝓝 (c.project x), c.edge y = 0 → f y = 0)).mono fun _ hy => hy (edge_project ..)
  funext i
  have hd := hz.pd_eq (i := i)
  rw [pd_comp (by rwa [project_eq he]) hp, pd_const, project_eq he] at hd
  change fderiv ℝ f x (pd i (fun y => id y - c.edge y • Pi.single 0 1) x) = 0 at hd
  rw [pd_fun_sub differentiableAt_id hs, pd_smul_const (c.diff_edge hx),
    pd_id, map_sub, map_smul, sub_eq_zero] at hd
  exact hd.trans (mul_comm _ _)

lemma normal_transform {c' : Chamber} {F : V 4 → V 4} (hx : sp x ≠ 0)
    (he : c.edge x = 0) (hf : DifferentiableAt ℝ F x)
    (hd : (jacmat F x).det ≠ 0) (hs : sp (F x) ≠ 0)
    (h : ∀ᶠ y in 𝓝 x, c.edge y = 0 → c'.edge (F y) = 0) :
    ∃ a : ℝ, a ≠ 0 ∧ (jacmat F x)ᵀ *ᵥ grad c'.edge (F x) = a • grad c.edge x := by
  have eq := grad_of_zero hx he ((c'.diff_edge hs).comp x hf) h
  have eq' := (grad_comp_transpose (c'.diff_edge hs) hf).symm.trans eq
  refine ⟨_, fun hz => ?_, eq'⟩
  have hu : IsUnit (jacmat F x)ᵀ := by
    rwa [Matrix.isUnit_iff_isUnit_det, Matrix.det_transpose, isUnit_iff_ne_zero]
  rw [hz, zero_smul, ← Matrix.mulVec_zero (jacmat F x)ᵀ] at eq'
  exact one_ne_zero ((pd_edge c' hs).symm.trans
    (congrFun (Matrix.mulVec_injective_of_isUnit hu eq') 0))

lemma null_iff (hx : sp x ≠ 0) (he : c.edge x = 0) (g) :
    bil g (eta 4 *ᵥ x) (eta 4 *ᵥ x) = 0 ↔ bil g (grad c.edge x) (grad c.edge x) = 0 := by
  simp only [eta_grad hx he, bil_smul_left, bil_smul_right,
    mul_eq_zero, neg_eq_zero, time_ne hx he, false_or]

lemma pull_null {c' : Chamber} {F : V 4 → V 4} (hx : sp x ≠ 0)
    (he : c.edge x = 0) (hf : DifferentiableAt ℝ F x)
    (hd : (jacmat F x).det ≠ 0) (hs : sp (F x) ≠ 0)
    (h : ∀ᶠ y in 𝓝 x, c.edge y = 0 → c'.edge (F y) = 0)
    {g} (h0 : bil g⁻¹ (eta 4 *ᵥ F x) (eta 4 *ᵥ F x) = 0) :
    bil (pull g (jacmat F x))⁻¹ (eta 4 *ᵥ x) (eta 4 *ᵥ x) = 0 := by
  obtain ⟨a, ha, eq⟩ := normal_transform hx he hf hd hs h
  rw [null_iff hs (h.self_of_nhds he), ← bil_inv_pull _ hd, eq,
    bil_smul_left, bil_smul_right] at h0
  rw [null_iff hx he]
  simpa only [mul_eq_zero, ha, false_or] using h0

end
end

end OAI.MathematicalPhysics.VacuumCollapse.SmoothBranching.NP.CE.Chamber
