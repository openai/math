module

public import OAI.MathematicalPhysics.VacuumCollapse.SmoothBranching.PRS.BlocksStageBox

/-!
# Orientation lemmas

Transfer a chamber view to Cartesian coordinates. See `Box` for
sign conventions. Only pointwise information needed, not a stationary
placement; useful also for caps.
-/

@[expose] public section

namespace OAI.MathematicalPhysics.VacuumCollapse.SmoothBranching.PRS.Box.Construction

set_option autoImplicit false
noncomputable section

open scoped VacuumCollapse.Extensions.Matrix

open Set Filter Sphere Cyl Render
open Real (exp)
open scoped Topology ContDiff Matrix Matrix.Norms.Elementwise FastInstances
  FastInstances.Elementwise
sb_fix_matrix

variable {g : Fabric} {u : V 4} {i : Bool} {A C : Mat 4 4} {q a b : ℝ}

theorem frame_chamber
    (h : FrameEq (met g (into i u)) A q a) (e : A = jacmat (into i) u * C)
    (ha : a = exp (-2 * u 0) * b) :
    FrameEq (gi (face i g) u) C q b where
  pos := pos_of_mul_pos_right (ha ▸ h.pos) (Real.exp_pos _).le
  eqn := by
    apply smul_right_injective _ (Real.exp_pos (-2 * u 0)).ne'
    dsimp only
    rw [← smul_pull, ← pull_into, ← pull_mul, ← e, h.eqn, smul_smul, ← ha]

theorem view_cart
    (h : FrameEq (met g (into i u)) A q a) (e : A = jacmat (into i) u * C)
    (hc : View (gi (face i g) u) C q b 1)
    (hl : Sliced (met (face i g) (ofI u)) ∧
      (ori .i (face i g) u).temporal (Pi.single 0 1)) :
    View (met g (into i u)) A q a (sign i) := by
  obtain ⟨hf, hp⟩ := hl
  have hs : Sliced (met g (into i u)) := (sliced_face i g (ofI_ne u)).mp hf
  have hg : (ori .i (face i g) u).Good := by
    cases i
    · rw [ori_false]
      exact (hs.good.pull (jac_into_det _ _)).scale (Real.exp_pos _)
    · rw [ori_true]
      exact (hs.good.reverse.pull (jac_into_det _ _)).scale (Real.exp_pos _)
  have he : Cone.ofSlice (gi (face i g) u) = ori .i (face i g) u := hg.slice_eq hp
  have hv (v) : (Cone.ofSlice (met g (into i u))).causal (sign i • (jacmat (into i) u *ᵥ v)) ↔
      (Cone.ofSlice (gi (face i g) u)).causal v := by
    rw [he]
    cases i
    · rw [ori_false, Cone.scale_causal _ (Real.exp_pos _), Cone.pull_causal _ (jac_into_det _ _)]
      simp only [sign, Bool.false_eq_true, ↓reduceIte, one_smul]
    · rw [ori_true, Cone.scale_causal _ (Real.exp_pos _), Cone.pull_causal _ (jac_into_det _ _),
        Cone.reverse_causal]
      simp only [sign, ↓reduceIte, neg_smul, one_smul]
  have hy := hc.causal_y
  rw [one_smul, ← hv, Matrix.mulVec_mulVec, ← e, ← single_pack4_one] at hy
  have hp := hs.causal_pos hy (smul_ne_zero (sign_ne i) (mulVec_ne_zero
    (mulVec_injective_iff_det_ne.mpr h.det) (by simp)))
  rw [Matrix.mulVec_single_one] at hp
  exact ⟨h, hs, sign_mul_self i, hp⟩

theorem view_cart_of_base
    (h : FrameEq (met g (into i u)) A q a) (e : A = jacmat (into i) u * C)
    (hr : rad (sp u) ≤ 0.14) (hc : View (gi (face i g) u) C q b 1)
    (hb : Base (face i g)) :
    View (met g (into i u)) A q a (sign i) :=
  view_cart h e hc ⟨hb.good _ (ofI_ne u), hb.tau _ hr⟩

theorem sliced_axis (hs : Sliced (met g (into i u))) (hu : sp u = 0) :
    Sliced (gi (face i g) u) := by
  rw [← sliced_smul_iff (Real.exp_pos (-2 * u 0)), ← pull_into]
  refine hs.pull_of_zero (jac_into_det _ _) (fun v hv => ?_)
  let L : V 4 →L[ℝ] ℝ := .proj 0
  let f (t : ℝ) := exp (-t) * (-sign i)
  have e : (fun z => into i z 0) =ᶠ[𝓝 u] f ∘ L := by
    have h : rad (sp u) < speed := by rw [hu, rad_zero]; exact speed_pos
    filter_upwards [(continuous_rad.comp continuous_sp).continuousAt.eventually (gt_mem_nhds h)]
      with z hz
    rw [into_speed _ hz.le]
    rfl
  have hd := fderiv_apply (diff_into i u) 0
  have df : DifferentiableAt ℝ f (L u) :=
    differentiableAt_id.neg.exp.mul (differentiableAt_const _)
  rw [e.fderiv_eq, fderiv_comp u df L.differentiableAt, L.fderiv] at hd
  rw [jacmat_mulVec]
  have eq := DFunLike.congr_fun hd.symm v
  rw [ContinuousLinearMap.comp_apply, ContinuousLinearMap.comp_apply,
    show L v = 0 from hv, map_zero] at eq
  exact eq

end

end OAI.MathematicalPhysics.VacuumCollapse.SmoothBranching.PRS.Box.Construction
