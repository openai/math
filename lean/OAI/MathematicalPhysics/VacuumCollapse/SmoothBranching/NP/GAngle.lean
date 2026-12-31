module
public import OAI.MathematicalPhysics.VacuumCollapse.SmoothBranching.NP.Basic
import OAI.MathematicalPhysics.VacuumCollapse.SmoothBranching.ManCoordsTX
import OAI.MathematicalPhysics.VacuumCollapse.SmoothBranching.ManCoordsMatrix
import OAI.MathematicalPhysics.VacuumCollapse.SmoothBranching.TensorRing.Gen
import Mathlib.Analysis.Calculus.FDeriv.Symmetric

/-!
# Elementary calculus on the cylinder

We use the standard sphere with its three direction fields (gradients of
the three Cartesian coordinates). All functions are defined on the ambient space,
and smoothness assumptions hold there, even when relations hold only on the cylinder.

No local oriented frame is needed for any of the characteristic calculations.
-/

namespace OAI.MathematicalPhysics.VacuumCollapse.SmoothBranching.NP

open scoped Extensions.Matrix

set_option autoImplicit false
sb_fix_matrix

public section

open SmoothBranching.Extensions
open scoped TensorRing.Gen

open _root_.Set _root_.Filter
open scoped Topology _root_.ContDiff Matrix Matrix.Norms.Elementwise

variable {p : V 4} {m n : ℕ∞ω}

lemma mem_cyl : p ∈ cyl ↔ rad (sp p) = 1 := Iff.rfl

lemma tx_mem_cyl {t : ℝ} {x : V 3} : tx t x ∈ cyl ↔ rad x = 1 := by rw [mem_cyl, sp_tx]

lemma cyl_dot (hp : p ∈ cyl) : ∑ i, sp p i * sp p i = 1 := rad_eq_one.mp hp

lemma cyl_sp_ne (hp : p ∈ cyl) : sp p ≠ 0 := by
  refine rad_pos_iff.mp ?_
  rw [mem_cyl.mp hp]
  exact zero_lt_one

lemma q_apply (p : V 4) (i j : Fin 3) :
    q p i j = (if i = j then 1 else 0) - sp p i * sp p j := by
  rw [q, Matrix.sub_apply, Matrix.one_apply, Matrix.vecMulVec_apply]

lemma q_symm (p : V 4) (i j : Fin 3) : q p i j = q p j i := by
  rw [q_apply, q_apply]
  tensor_ring

lemma q_sp (hp : p ∈ cyl) (i : Fin 3) : ∑ j, q p i j * sp p j = 0 := by
  simp only [q_apply]
  tensor_ring [cyl_dot hp]

lemma q_mul (hp : p ∈ cyl) (i j : Fin 3) :
    ∑ k, q p i k * q p k j = q p i j := by
  simp only [q_apply]
  tensor_ring [cyl_dot hp]

lemma q_trace (hp : p ∈ cyl) : ∑ i, q p i i = 2 := by
  simp only [q_apply, ↓reduceIte]
  tensor_ring [cyl_dot hp]

lemma ea_zero (i : Fin 3) (p : V 4) : ea i p 0 = 0 := rfl

lemma ea_succ (i : Fin 3) (p : V 4) (j : Fin 3) : ea i p j.succ = q p j i :=
  tx_succ ..

lemma ea_sp (hp : p ∈ cyl) : ∑ i, sp p i • ea i p = 0 := by
  funext j
  refine Fin.cases ?_ (fun j => ?_) j
  · simp only [Finset.sum_apply, Pi.smul_apply, ea_zero, smul_zero, Finset.sum_const_zero,
      Pi.zero_apply]
  · simp only [Finset.sum_apply, Pi.smul_apply, ea_succ, smul_eq_mul, Pi.zero_apply]
    tensor_ring [q_sp hp]

lemma q_project {F : Type*} [AddCommGroup F] [Module ℝ F] {g : Fin 3 → F}
    (hg : ∑ i, sp p i • g i = 0) (i : Fin 3) : ∑ j, q p i j • g j = g i := by
  simp only [q_apply, sub_smul, ite_smul, one_smul, zero_smul, mul_smul]
  rw [Finset.sum_sub_distrib, ← Finset.smul_sum, hg, smul_zero, sub_zero,
    Finset.sum_ite_eq, ite_eq_left (Finset.mem_univ _)]

lemma cd_q : ContDiff ℝ m q := by
  refine contDiff_matrix.mpr fun i j => ?_
  simp only [q_apply]
  exact contDiff_const.sub <|
    (contDiff_apply ℝ ℝ i.succ).mul (contDiff_apply ℝ ℝ j.succ)

lemma cd_ea (i : Fin 3) : ContDiff ℝ m (ea i) :=
  contDiff_const.tx (contDiff_pi.mpr (fun j => cd_q.matrix_elem j i))

variable {F : Type*} [NormedAddCommGroup F] [NormedSpace ℝ F]
variable {f g : V 4 → F}

lemma cd_da (hf : ContDiffAt ℝ n f p) (hmn : m + 1 ≤ n) (i : Fin 3) :
    ContDiffAt ℝ m (da i f) p :=
  (hf.fderiv_right hmn).clm_apply (cd_ea i).contDiffAt

lemma da_tangent (f : V 4 → F) (hp : p ∈ cyl) :
    ∑ i, sp p i • da i f p = 0 := by
  simp only [da, ← map_smul, ← map_sum, ea_sp hp, map_zero]

lemma da_project (f : V 4 → F) (hp : p ∈ cyl) (i : Fin 3) :
    ∑ j, q p i j • da j f p = da i f p :=
  q_project (da_tangent f hp) i

/-- Retraction onto the cylinder (off the vertical axis). -/
@[expose] noncomputable def toCyl (p : V 4) : V 4 := tx (p 0) ((dir ∘ sp) p)

lemma toCyl_mem (hp : sp p ≠ 0) : toCyl p ∈ cyl :=
  tx_mem_cyl.mpr (rad_dir hp)

lemma toCyl_eq (hp : p ∈ cyl) : toCyl p = p := by
  rw [toCyl, Function.comp_apply, dir_eq (mem_cyl.mp hp), tx_sp]

lemma cd_toCyl (hp : sp p ≠ 0) : ContDiffAt ℝ m toCyl p :=
  (contDiff_apply ℝ ℝ (0 : Fin 4)).contDiffAt.tx
    ((contDiffAt_dir hp).comp p contDiff_sp.contDiffAt)

lemma df_toCyl (hp : sp p ≠ 0) : DifferentiableAt ℝ toCyl p :=
  (cd_toCyl hp).differentiableAt one_ne_zero

lemma tendsto_toCyl (hp : p ∈ cyl) : Tendsto toCyl (𝓝 p) (𝓝[cyl] p) := by
  refine tendsto_nhdsWithin_iff.mpr ⟨?_, ?_⟩
  · simpa only [toCyl_eq hp] using (df_toCyl (cyl_sp_ne hp)).continuousAt.tendsto
  · exact (continuous_sp.continuousAt.eventually_ne (cyl_sp_ne hp)).mono (fun _ => toCyl_mem)

private lemma pd_toCyl (hp : sp p ≠ 0) (i : Fin 4) :
    pd i toCyl p = tx (if 0 = i then 1 else 0)
      (fderiv ℝ dir (sp p) (sp (Pi.single i 1))) := by
  have hd := differentiableAt_dir hp
  unfold toCyl
  rw [pd_tx (differentiableAt_apply 0 p) (hd.comp p (differentiable_sp p)), pd_proj,
      pd_comp hd (differentiable_sp p), pd_sp]

lemma pd0_toCyl (hp : sp p ≠ 0) : pd 0 toCyl p = Pi.single 0 1 := by
  rw [pd_toCyl hp, ite_eq_left rfl, sp_single_zero, map_zero, tx_single_zero]

lemma pd_succ_toCyl (hp : p ∈ cyl) (i : Fin 3) :
    pd i.succ toCyl p = ea i p := by
  have hp' := cyl_sp_ne hp
  rw [pd_toCyl hp', ite_eq_right (Ne.symm (Fin.succ_ne_zero i)), sp_single_succ, fderiv_dir hp',
      mem_cyl.mp hp, dir_eq (mem_cyl.mp hp), inv_one, one_smul, dotProduct_single_one, ea]
  refine congrArg (tx 0) ?_
  funext j
  rw [Pi.sub_apply, Pi.single_apply, Pi.smul_apply, smul_eq_mul, q_apply, mul_comm]

lemma pd0_comp_toCyl (hp : p ∈ cyl) (hf : DifferentiableAt ℝ f p) :
    pd 0 (f ∘ toCyl) p = pd 0 f p := by
  have hp' := cyl_sp_ne hp
  have hf' : DifferentiableAt ℝ f (toCyl p) := by rwa [toCyl_eq hp]
  rw [pd_comp hf' (df_toCyl hp'), toCyl_eq hp, pd0_toCyl hp', pd]

lemma pd_succ_comp_toCyl (hp : p ∈ cyl) (hf : DifferentiableAt ℝ f p) (i : Fin 3) :
    pd i.succ (f ∘ toCyl) p = da i f p := by
  have hf' : DifferentiableAt ℝ f (toCyl p) := by rwa [toCyl_eq hp]
  rw [pd_comp hf' (df_toCyl (cyl_sp_ne hp)), toCyl_eq hp, pd_succ_toCyl hp, da]

lemma pd0_congr (hp : p ∈ cyl) (h : f =ᶠ[𝓝[cyl] p] g)
    (hf : DifferentiableAt ℝ f p) (hg : DifferentiableAt ℝ g p) :
    pd 0 f p = pd 0 g p := by
  rw [← pd0_comp_toCyl hp hf, ← pd0_comp_toCyl hp hg]
  exact (h.comp_tendsto (tendsto_toCyl hp)).pd_eq

lemma da_congr (hp : p ∈ cyl) (h : f =ᶠ[𝓝[cyl] p] g)
    (hf : DifferentiableAt ℝ f p) (hg : DifferentiableAt ℝ g p) (i : Fin 3) :
    da i f p = da i g p := by
  rw [← pd_succ_comp_toCyl hp hf, ← pd_succ_comp_toCyl hp hg]
  exact (h.comp_tendsto (tendsto_toCyl hp)).pd_eq

lemma pd0_sp (p : V 4) : pd 0 sp p = 0 := by rw [pd_sp, sp_single_zero]

lemma da_sp (p : V 4) (i j : Fin 3) : da i sp p j = q p j i := by
  rw [da, show sp = ⇑(spCLM 3) from rfl, ContinuousLinearMap.fderiv, spCLM_apply,
      ea, sp_tx]

lemma df_q (p : V 4) : DifferentiableAt ℝ q p :=
  cd_q.contDiffAt.differentiableAt one_ne_zero

lemma df_ea (i : Fin 3) (p : V 4) : DifferentiableAt ℝ (ea i) p :=
  (cd_ea i).contDiffAt.differentiableAt one_ne_zero

private lemma df_q_entry (p v : V 4) (i j : Fin 3) :
    fderiv ℝ (fun y => q y i j) p v = fderiv ℝ q p v i j := by
  change fderiv ℝ (⇑(entryL i j) ∘ q) p v = _
  rw [fderiv_comp p (entryL i j).differentiableAt (df_q p), ContinuousLinearMap.fderiv]
  rfl

lemma fderiv_q (p v : V 4) (i j : Fin 3) :
    fderiv ℝ q p v i j = -(sp p i * sp v j + sp p j * sp v i) := by
  rw [← df_q_entry]
  simp only [q_apply]
  have hd (i : Fin 3) : DifferentiableAt ℝ (fun y => sp y i) p :=
    differentiableAt_apply i.succ p
  rw [fderiv_const_sub, fderiv_fun_mul (hd i) (hd j), fderiv_apply (differentiable_sp p),
      fderiv_apply (differentiable_sp p), show sp = ⇑(spCLM 3) from rfl, ContinuousLinearMap.fderiv]
  rfl

lemma da_q (p : V 4) (i j k : Fin 3) :
    da i q p j k = -(sp p j * q p k i + sp p k * q p j i) := by
  rw [da, fderiv_q, ea, sp_tx]

lemma pd0_q (p : V 4) : pd 0 q p = 0 := by
  ext i j
  rw [pd, fderiv_q, sp_single_zero]
  simp

private lemma fderiv_ea (p v : V 4) (j : Fin 3) :
    fderiv ℝ (ea j) p v = tx 0 (fun k => fderiv ℝ q p v k j) := by
  funext a
  have h : fderiv ℝ (fun y => ea j y a) p v = fderiv ℝ (ea j) p v a := by
    rw [fderiv_apply (df_ea j p)]
    rfl
  rw [← h]
  clear h
  refine Fin.cases ?_ (fun k => ?_) a
  · simp only [ea_zero, fderiv_fun_const, Pi.zero_apply, zero_apply, tx_zero]
  · simp only [ea_succ, df_q_entry, tx_succ]

lemma pd0_ea (p : V 4) (i : Fin 3) : pd 0 (ea i) p = 0 := by
  rw [pd, fderiv_ea]
  change tx 0 (fun k => pd 0 q p k i) = _
  rw [pd0_q]
  exact tx_zero_zero

lemma da_ea (p : V 4) (i j : Fin 3) :
    da i (ea j) p = tx 0 (fun k => da i q p k j) :=
  fderiv_ea ..

lemma da_ea_comm (p : V 4) (i j : Fin 3) :
    da i (ea j) p - da j (ea i) p = sp p i • ea j p - sp p j • ea i p := by
  rw [da_ea, da_ea]
  funext a
  refine Fin.cases ?_ (fun k => ?_) a
  · simp only [Pi.sub_apply, Pi.smul_apply, tx_zero, ea_zero, smul_zero]
  · simp only [Pi.sub_apply, Pi.smul_apply, tx_succ, ea_succ, da_q, smul_eq_mul]
    tensor_ring [q_symm p]

private lemma fderiv_apply_deriv (hf : ContDiffAt ℝ 2 f p)
    {w : V 4 → V 4} (hw : DifferentiableAt ℝ w p) (v : V 4) :
    fderiv ℝ (fun y => fderiv ℝ f y (w y)) p v =
      fderiv ℝ f p (fderiv ℝ w p v) + fderiv ℝ (fderiv ℝ f) p v (w p) := by
  have hd := (hf.fderiv_right (m := 1) le_rfl).differentiableAt one_ne_zero
  rw [fderiv_clm_apply hd hw]
  rfl

lemma pd0_da (hf : ContDiffAt ℝ 2 f p) (i : Fin 3) :
    pd 0 (da i f) p = da i (pd 0 f) p := by
  unfold pd da
  rw [fderiv_apply_deriv hf (df_ea i p), fderiv_apply_deriv hf (differentiableAt_const _),
      fderiv_fun_const, (hf.isSymmSndFDerivAt (by simp)).eq]
  congr 2
  exact pd0_ea p i

lemma da_comm (hf : ContDiffAt ℝ 2 f p) (i j : Fin 3) :
    da i (da j f) p - da j (da i f) p = sp p i • da j f p - sp p j • da i f p := by
  unfold da
  rw [fderiv_apply_deriv hf (df_ea j p), fderiv_apply_deriv hf (df_ea i p),
      (hf.isSymmSndFDerivAt (by simp)).eq, add_sub_add_right_eq_sub, ← map_sub]
  change fderiv ℝ f p (da i (ea j) p - da j (ea i) p) = _
  rw [da_ea_comm, map_sub, map_smul, map_smul]

/-- Angular derivative from Cartesian partials. -/
lemma da_eq_sum (f : V 4 → F) (p : V 4) (i : Fin 3) :
    da i f p = ∑ j, q p j i • pd j.succ f p := by
  simp only [pd, ← map_smul, ← map_sum]
  refine congrArg (fderiv ℝ f p) ?_
  funext a
  refine Fin.cases ?_ (fun j => ?_) a
  · simp [ea_zero, Ne.symm (Fin.succ_ne_zero _)]
  · simp [ea_succ, Pi.single_apply]

lemma tx_tangent (p : V 4) (v : V 3) (hv : sp p ⬝ᵥ v = 0) :
    tx 0 v = ∑ i, v i • ea i p := by
  funext a
  refine Fin.cases ?_ (fun j => ?_) a
  · simp [ea_zero]
  · simp only [tx_succ, Finset.sum_apply, Pi.smul_apply, ea_succ, q_apply]
    unfold dotProduct at hv
    tensor_ring [hv]

lemma fderiv_tangent (f : V 4 → F) {v : V 4} (hv : sp p ⬝ᵥ sp v = 0) :
    fderiv ℝ f p v = v 0 • pd 0 f p + ∑ i, sp v i • da i f p := by
  simp only [pd, da, ← map_smul, ← map_sum, ← map_add]
  refine congrArg (fderiv ℝ f p) ?_
  rw [← tx_tangent p (sp v) hv, ← tx_single_zero, ← tx_smul, ← tx_add, mul_one,
      smul_zero, add_zero, zero_add, tx_sp]

end

end OAI.MathematicalPhysics.VacuumCollapse.SmoothBranching.NP
