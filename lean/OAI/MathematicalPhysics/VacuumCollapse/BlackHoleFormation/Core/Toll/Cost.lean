module

public import OAI.MathematicalPhysics.VacuumCollapse.BlackHoleFormation.Core.Toll.API
public import OAI.MathematicalPhysics.VacuumCollapse.BlackHoleFormation.Core.SphereListen
import Mathlib.Analysis.SpecialFunctions.Log.Deriv
import OAI.MathematicalPhysics.VacuumCollapse.SmoothBranching.Bichar.Ray
public import OAI.MathematicalPhysics.VacuumCollapse.SmoothBranching.Geometry.Sheet.HorizonBasic
import OAI.MathematicalPhysics.VacuumCollapse.SmoothBranching.ManODEPath

/-!
# Tiny-disk steering: evolution of angle and cost
-/

noncomputable section

namespace OAI.MathematicalPhysics.VacuumCollapse.BlackHoleFormation.Core.Toll

set_option autoImplicit false
set_option genSizeOf false
set_option genInjectivity false

open SmoothBranching SmoothBranching.Extensions
open scoped VacuumCollapse.Extensions.Matrix

open _root_.Set _root_.Filter SmoothBranching.Bichar
open scoped _root_.ContDiff Topology _root_.Matrix Matrix.Norms.Elementwise
open scoped SmoothBranching.FastInstances SmoothBranching.FastInstances.Elementwise
sb_fix_matrix

open SmoothBranching.Geometry

/-- Actual step and cost rates on the sheet, in chamber time. -/
public lemma rates {g : Met} {h : Sheet} (hv : h.Valid g) (s t : ℝ) (x : V 3) :
    let a := actual g h t (h.step g s x t)
    HasDerivAt (fun u => Listen.cost g h s u x) (-a.1) t ∧
    HasDerivAt (fun u => h.step g s x u) (-a.2) t := by
  let w := h.step g s x
  let e := ray g s (h.phase s x)
  let p := fun u => (e u).2
  have eq (u) : normed (e u) = h.phase u (w u) := hv.invariant s x u
  have ex (u) : (e u).1 = (h.phase u (w u)).1 := by
    rw [← eq, normed_fst]
  have ep (u) : p u = rad (p u) • h.p u (w u) := by
    have hpu : dir (p u) = h.p u (w u) := congrArg Prod.snd (eq u)
    rw [← hpu, rad_smul_dir]
  have pos (u) : 0 < rad (p u) := (hv.lives s x u).rad_pos
  have ew (u) : angle (w u) = w u := angle_angle _
  have ef (u) : w u ⬝ᵥ p u = rad (p u) * h.facing u (w u) := by
    rw [Sheet.facing, ew, dotProduct_comm (h.p _ _)]
    conv_lhs => rw [ep, dotProduct_smul, smul_eq_mul]
  have ne (u) : w u ⬝ᵥ p u ≠ 0 := ef u ▸ mul_ne_zero (pos u).ne' (hv.facing_ne _ _)
  have hc : (fun u => Listen.cost g h s u x) =
      fun u => Real.log (h.facing s x) - Real.log (w u ⬝ᵥ p u) := by
    funext u
    have hp : rad (h.phase s x).2 = 1 := hv.unit s x
    rw [Listen.cost, Sheet.m, mult, hp, ← Real.log_div (hv.facing_ne _ _) (ne u),
      ef, ← div_div, div_mul_eq_mul_div, one_mul]
  let v := Bichar.vel (g (h.pt t (w t))) (h.p t (w t))
  let f := force g (h.pt t (w t)) (h.p t (w t))
  have he : HasDerivAt e (v, rad (p t) • f) t := by
    have hfield : field g (t, e t) = (v, rad (p t) • f) := by
      unfold field
      change (Bichar.vel (g (tx t (e t).1)) (p t), force g (tx t (e t).1) (p t)) = _
      conv_lhs =>
        rw [ex, ep, vel_smul _ _ (pos t), force_smul _ _ _ (pos t).le]
      rfl
    rw [← hfield]
    exact (hv.lives s x t).deriv
  have hx : (e t).1 ≠ 0 := by
    rw [ex]
    exact smul_ne_zero (hv.pos _ _).ne'
      (rad_pos_iff.mp (by rw [rad_angle]; exact zero_lt_one))
  let d := fderiv ℝ angle (h.phase t (w t)).1 v
  have hd : HasDerivAt w d t := by
    dsimp only [d]
    rw [← ex]
    exact (contDiffAt_angle hx).differentiableAt_one.hasFDerivAt.comp_hasDerivAt t
      ((ContinuousLinearMap.fst ℝ (V 3) (V 3)).hasFDerivAt.comp_hasDerivAt t he)
  have dp : HasDerivAt p (rad (p t) • f) t :=
    (ContinuousLinearMap.snd ℝ (V 3) (V 3)).hasFDerivAt.comp_hasDerivAt t he
  dsimp only [actual]
  rw [hc, neg_neg]
  refine ⟨?_, hd⟩
  have dl := ((hd.dotProduct dp).log (ne t)).const_sub (Real.log (h.facing s x))
  have f1 : d ⬝ᵥ p t = rad (p t) * (d ⬝ᵥ h.p t (w t)) := by
    conv_lhs => rw [ep, dotProduct_smul, smul_eq_mul]
  refine dl.congr_deriv ?_
  rw [f1, dotProduct_smul, smul_eq_mul, ← mul_add, ef,
    mul_div_mul_left _ _ (pos t).ne', add_comm]
  change _ = -((angle (w t) ⬝ᵥ f + d ⬝ᵥ h.p t (w t)) / _)
  rw [ew]

section
variable {E : Type*} [NormedAddCommGroup E] [NormedSpace ℝ E]

private lemma gron_fwd {s t : ℝ} (st : s ≤ t) (v : ℝ → E) (F : ℝ → ℝ)
    (vs : ‖v s‖ ≤ 4)
    (diff : ∀ u ∈ Icc s t, ∃ v' f, HasDerivAt v v' u ∧ HasDerivAt F f u ∧ ‖v'‖ ≤ f * ‖v u‖) :
    ‖v t‖ ≤ 4 * Real.exp (F t - F s) := by
  choose! dv df vd fd hd using diff
  let B (ε u : ℝ) := 4 * Real.exp (F u - F s + (u-s)*ε)
  have ct : Continuous fun ε => B ε t := by fun_prop
  suffices ‖v t‖ ≤ B 0 t by simpa [B]
  refine ge_of_tendsto (ct.continuousAt.mono_left (nhdsWithin_le_nhds (s := Ioi 0))) ?_
  filter_upwards [self_mem_nhdsWithin] with ε (hε : ε ∈ Ioi 0)
  have bd u (hu : u ∈ Icc s t) : HasDerivAt (B ε) ((df u + ε) * B ε u) u := by
    refine ((((fd u hu).sub_const _).add
      (((hasDerivAt_id' u).sub_const _).mul_const ε)).exp.const_mul _).congr_deriv ?_
    rw [one_mul, ← mul_assoc, mul_comm]
    rfl
  apply image_norm_le_of_norm_deriv_right_lt_deriv_boundary'
    (fun u hu => (vd u hu).continuousAt.continuousWithinAt)
    (fun u hu => (vd u (Ico_subset_Icc_self hu)).hasDerivWithinAt)
    (by simpa [B]) (fun u hu => (bd u hu).continuousAt.continuousWithinAt)
    (fun u hu => (bd u (Ico_subset_Icc_self hu)).hasDerivWithinAt) _ (right_mem_Icc.mpr st)
  intro u hu he
  refine (hd u (Ico_subset_Icc_self hu)).trans_lt ?_
  rw [he]
  exact mul_lt_mul_of_pos_right (lt_add_of_pos_right _ hε) (by unfold B; positivity)

private lemma gron {s t : ℝ} (v : ℝ → E) (F : ℝ → ℝ)
    (vs : ‖v s‖ ≤ 4)
    (diff : ∀ u ∈ uIcc s t, ∃ v' f, HasDerivAt v v' u ∧ HasDerivAt F f u ∧ ‖v'‖ ≤ f * ‖v u‖) :
    ‖v t‖ ≤ 4 * Real.exp |F t - F s| := by
  have ineq d : 4 * Real.exp d ≤ 4 * Real.exp |d| :=
    mul_le_mul_of_nonneg_left (Real.exp_le_exp.mpr (le_abs_self _)) (by norm_num)
  rcases le_total s t with st|ts
  · rw [uIcc_of_le st] at diff
    exact (gron_fwd st v F vs diff).trans (ineq _)
  rw [uIcc_of_ge ts] at diff
  rw [abs_sub_comm]
  refine le_trans ?_ (ineq _)
  have key := gron_fwd (neg_le_neg ts) (fun u => v (-u)) (fun u => -F (-u)) (by simpa)
  simp only [neg_neg, neg_sub_neg] at key
  apply key
  intro u hu
  obtain ⟨v', f, vd, fd, h⟩ := diff (-u)
    ⟨le_neg.mpr hu.2, neg_le.mp hu.1⟩
  have d := (hasDerivAt_id' u).neg
  exact ⟨_, _, vd.scomp_of_eq u d rfl, (fd.scomp_of_eq u d rfl).neg, by simpa⟩

end

public lemma proj_bound {x : V 3} (hx : rad x = 1) : ‖fderiv ℝ angle x‖ ≤ 4 := by
  refine ContinuousLinearMap.opNorm_le_bound _ (by norm_num) (fun v => ?_)
  have hn := rad_pos_iff.mp (show 0 < rad x by rw [hx]; exact zero_lt_one)
  rw [fderiv_angle hn, hx, angle_eq hx, inv_one, one_smul]
  refine (norm_sub_le ..).trans ?_
  rw [norm_smul, Real.norm_eq_abs]
  refine (add_le_add le_rfl (mul_le_mul (abs_dotProduct_le x v)
    (norm_le_rad x) (norm_nonneg x) (mul_nonneg (rad_nonneg x) (rad_nonneg v)))).trans ?_
  rw [hx, one_mul, mul_one]
  have : rad v ≤ 3 * ‖v‖ := (rad_le v).trans
    (mul_le_mul_of_nonneg_right (Real.sqrt_le_iff.mpr (by norm_num)) (norm_nonneg v))
  refine (add_le_add le_rfl this).trans_eq ?_
  ring

public lemma jac_deriv [Sheet.RayAPI] {g : Met} {h : Sheet} (hv : h.Valid g)
    (W : ℝ × V 3 → V 3) (eq : ∀ t x, rad x = 1 → W (t,x) = (actual g h t x).2)
    (cd : ∀ q, rad q.2 = 1 → ContDiffAt ℝ 1 W q)
    (s : ℝ) {x : V 3} (hx : rad x = 1) (u : ℝ) :
    HasDerivAt (h.jac g s x)
      (((-fderiv ℝ W (u,h.step g s x u)).comp
        (ContinuousLinearMap.inr ℝ ℝ (V 3))).comp (h.jac g s x u)) u := by
  let y (q : ℝ × V 3) := h.step g s q.2 q.1
  have yc : ContDiffAt ℝ 1 y (u,x) :=
    (hv.raw.cd_step s hx u).comp (u,x) (f := fun q => (s,q.2,q.1))
      (contDiffAt_const.prodMk (contDiffAt_snd.prodMk contDiffAt_fst))
  have wc : ContDiffAt ℝ 1 (-W) (u,y (u,x)) := (cd _ (h.rad_step ..)).neg
  have k := ode_variation yc wc (.of_forall (fun p => by
    rw [Pi.neg_apply, eq _ _ (h.rad_step ..)]
    exact (rates hv s p.1 p.2).2))
  unfold odeDx at k
  rw [fderiv_slice2 wc.differentiableAt_one, fderiv_neg] at k
  exact k

/-- Bound forward and backward Jacobians by integrating any bound
`‖D W‖ ≤ F'` along the trajectory. `W` is any off-sphere extension of
the actual angular velocity in the shrinking direction. -/
public lemma jac_bound [Sheet.RayAPI] {g : Met} {h : Sheet} (hv : h.Valid g)
    (W : ℝ × V 3 → V 3) (eq : ∀ t x, rad x = 1 → W (t,x) = (actual g h t x).2)
    (cd : ∀ q, rad q.2 = 1 → ContDiffAt ℝ 1 W q)
    (s t : ℝ) {x : V 3} (hx : rad x = 1) (F : ℝ → ℝ)
    (diff : ∀ u ∈ uIcc s t, ∃ f, HasDerivAt F f u ∧ ‖fderiv ℝ W (u, h.step g s x u)‖ ≤ f) :
    h.b g s x t ≤ 4 * Real.exp |F t - F s| ∧ h.a g s x t ≤ 4 * Real.exp |F t - F s| := by
  suffices H : ∀ s t x, rad x = 1 →
      (∀ u ∈ uIcc s t, ∃ f, HasDerivAt F f u ∧ ‖fderiv ℝ W (u, h.step g s x u)‖ ≤ f) →
      h.b g s x t ≤ 4 * Real.exp |F t - F s| by
    refine ⟨H _ _ _ hx diff, ?_⟩
    rw [abs_sub_comm]
    apply H t s _ (h.rad_step ..)
    simpa only [uIcc_comm t, hv.raw.step_comp]
  intro s t x hx d
  refine gron (h.jac g s x) F ?_ ?_
  · rw [hv.raw.jac_self]
    exact proj_bound hx
  intro u hu
  obtain ⟨f, fd, hf⟩ := d u hu
  refine ⟨_, f, jac_deriv hv W eq cd s hx u, fd,
    (ContinuousLinearMap.opNorm_comp_le ..).trans
      (mul_le_mul_of_nonneg_right ?_ (norm_nonneg _))⟩
  refine (ContinuousLinearMap.opNorm_comp_le ..).trans ?_
  rw [norm_neg]
  exact (mul_le_of_le_one_right (norm_nonneg _)
    (ContinuousLinearMap.norm_inr_le_one ..)).trans hf

end OAI.MathematicalPhysics.VacuumCollapse.BlackHoleFormation.Core.Toll
