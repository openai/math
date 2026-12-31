module

public import OAI.MathematicalPhysics.VacuumCollapse.SmoothBranching.Sphere.Rechart.Rechart
public import OAI.MathematicalPhysics.VacuumCollapse.SmoothBranching.Geometry.TubeDefs
import OAI.MathematicalPhysics.VacuumCollapse.SmoothBranching.LorSliced
import OAI.MathematicalPhysics.VacuumCollapse.SmoothBranching.Cyl.CalTemporal
import OAI.MathematicalPhysics.VacuumCollapse.SmoothBranching.ManCoordsMatrix
import OAI.MathematicalPhysics.VacuumCollapse.SmoothBranching.PDEPrincipalCalc

/-!
# Metric transfer for the neck rechart

Xc1.1 continued. The physical time coordinate being unchanged, the rechart preserves
slicing and the antecedent self-similarity. The metric is an exact pullback also
in E and D coordinates. In particular, we track oriented radial temporal faces.
This is used to arrange them at fixed radii in the new chart.
-/

namespace OAI.MathematicalPhysics.VacuumCollapse.SmoothBranching.Sphere.Rechart

set_option autoImplicit false
public section
noncomputable section

open SmoothBranching.Extensions
open scoped VacuumCollapse.Extensions.Matrix

open _root_.Set _root_.Filter Cyl _root_.Matrix
open scoped Topology _root_.ContDiff Matrix.Norms.Elementwise FastInstances
  FastInstances.Elementwise
sb_fix_matrix

variable (R : Rechart) {z : V 4} {g : Fabric}

/-! ## Physical Jacobian -/

theorem diff_map (hz : z ≠ 0) : DifferentiableAt ℝ R.map z :=
  (R.cd_map hz).differentiableAt (by simp)

private theorem jac_linv {φ ψ : V 4 → V 4} (hi : Function.LeftInverse ψ φ)
    (hφ : DifferentiableAt ℝ φ z) (hψ : DifferentiableAt ℝ ψ (φ z)) :
    jacmat ψ (φ z) * jacmat φ z = 1 := by
  rw [← jacmat_comp hψ hφ, show ψ ∘ φ = id from funext hi, jacmat_id]

theorem jac_symm_map (hz : z ≠ 0) :
    jacmat R.symm.map (R.map z) * jacmat R.map z = 1 :=
  jac_linv R.symm_map_map (R.diff_map hz) (R.symm.diff_map (R.map_ne_zero hz))

theorem det_map (hz : z ≠ 0) : (jacmat R.map z).det ≠ 0 :=
  det_ne_zero_of_left_inverse (R.jac_symm_map hz)

theorem jac_map_time (hz : z ≠ 0) (v : V 4) :
    (jacmat R.map z *ᵥ v) 0 = v 0 := by
  let L : V 4 →L[ℝ] ℝ := ContinuousLinearMap.proj 0
  have e : L ∘ R.map = L := funext R.map_time
  have h := L.hasFDerivAt.comp z (R.diff_map hz).hasFDerivAt
  rw [e] at h
  rw [jacmat_mulVec]
  exact DFunLike.congr_fun (h.unique L.hasFDerivAt) v

theorem jac_map_pos_smul {a : ℝ} (ha : 0 < a) (z : V 4) :
    jacmat R.map (a • z) = jacmat R.map z := by
  by_cases hz : z = 0
  · rw [hz, smul_zero]
  let L := a • (ContinuousLinearMap.id ℝ (V 4))
  have h := (R.diff_map (z := L z) (smul_ne_zero ha.ne' hz)).hasFDerivAt.comp z L.hasFDerivAt
  rw [show R.map ∘ L = L ∘ R.map from funext (R.map_pos_smul ha)] at h
  have e := h.unique (L.hasFDerivAt.comp z (R.diff_map hz).hasFDerivAt)
  refine Matrix.ext_of_mulVec_single fun i => ?_
  rw [jacmat_mulVec, jacmat_mulVec]
  apply smul_right_injective _ ha.ne'
  beta_reduce
  rw [← map_smul]
  exact DFunLike.congr_fun e (Pi.single i 1)

theorem germ_map_left (hz : z ≠ 0) (h : lat z < cut 0.145) : R.map =ᶠ[𝓝 z] id :=
  ((contDiffAt_lat (k := 0) hz).continuousAt.eventually (ge_mem_nhds h)).mono
    fun _ => R.map_left

theorem germ_map_right (hz : z ≠ 0) (h : cut 0.205 < lat z) : R.map =ᶠ[𝓝 z] id :=
  ((contDiffAt_lat (k := 0) hz).continuousAt.eventually (le_mem_nhds h)).mono
    fun _ => R.map_right

/-! ## Metric charting -/

theorem good (hg : Good g) : Good (R.fabric g) := by
  intro z hz
  rw [met_fabric]
  exact (hg _ (R.map_ne_zero hz)).pull_of_zero (R.det_map hz)
    fun v hv => (R.jac_map_time hz v).trans hv

theorem fabric_apply (g : Fabric) (z : V 4) :
    R.fabric g z = EAlg.ten (pull (met g (R.map z)) (jacmat R.map z)) := by
  rw [← met_fabric, met, EAlg.ten_mat]

theorem fabric_id (g : Fabric) (h : R.map =ᶠ[𝓝 z] id) : R.fabric g z = g z := by
  rw [fabric_apply, h.self_of_nhds, h.jacmat_eq, jacmat_id, pull_one, met, EAlg.ten_mat]
  rfl

theorem fabric_left (g : Fabric) (hz : z ≠ 0) (h : lat z < cut 0.145) :
    R.fabric g z = g z := R.fabric_id g (R.germ_map_left hz h)

theorem fabric_right (g : Fabric) (hz : z ≠ 0) (h : cut 0.205 < lat z) :
    R.fabric g z = g z := R.fabric_id g (R.germ_map_right hz h)

theorem fabric_at_zero (hz : g 0 = 0) : R.fabric g 0 = 0 := by
  rw [fabric_apply, met, map_zero, hz, _root_.map_zero, zero_pull, _root_.map_zero]

theorem fabric_add (g h : Fabric) : R.fabric (g + h) = R.fabric g + R.fabric h := by
  funext z
  rw [Pi.add_apply, fabric_apply, fabric_apply, fabric_apply,
    met, Pi.add_apply, map_add, add_pull, map_add]
  rfl

theorem fabric_smul (a : ℝ) (g : Fabric) : R.fabric (a • g) = a • R.fabric g := by
  funext z
  rw [Pi.smul_apply, fabric_apply, fabric_apply, met, Pi.smul_apply, map_smul, smul_pull, map_smul]
  rfl

theorem fabric_fabric (g : Fabric) (hz : z ≠ 0) :
    R.fabric (R.symm.fabric g) z = g z := by
  rw [fabric_apply, met_fabric, ← pull_mul, R.jac_symm_map hz, symm_map_map,
    pull_one, met, EAlg.ten_mat]

open Render

theorem fabric_dilate {a : ℝ} (ha : 0 < a) (g : Fabric) :
    R.fabric (dilate a g) = dilate a (R.fabric g) := by
  funext z
  rw [dilate_apply, fabric_apply, fabric_apply, map_pos_smul _ ha, jac_map_pos_smul _ ha]
  rfl

theorem fabric_scroll (j : ℤ) (g : Fabric) :
    R.fabric (scroll j g) = scroll j (R.fabric g) :=
  R.fabric_dilate (a := 2 ^ j) (by positivity) g

theorem loops {p : ℕ} (h : Loops p g) : Loops p (R.fabric g) := by
  rw [Loops, ← fabric_scroll, h.eq]

theorem echo {p : ℕ} (h : Echo p g) : Echo p (R.fabric g) :=
  (R.loops ((loops_field _).mpr h)).echo

theorem isCSS (h : IsCSS g) : IsCSS (R.fabric g) := by
  intro a ha
  rw [← R.fabric_dilate ha, h a ha]

theorem seed_loops {s : Seed} {p : ℕ} (h : Loops p s) : Loops p (R.seed s) :=
  (R.loops h.fst).prod h.snd

theorem seed_css {s : Seed} (h : IsCSS s) : IsCSS (R.seed s) :=
  (R.isCSS h.fst).prod h.snd

theorem seed_add (s t : Seed) : R.seed (s + t) = R.seed s + R.seed t :=
  Prod.ext (R.fabric_add s.1 t.1) rfl

theorem seed_smul (a : ℝ) (s : Seed) : R.seed (a • s) = a • R.seed s :=
  Prod.ext (R.fabric_smul a s.1) rfl

theorem seed_scroll (j : ℤ) (s : Seed) : R.seed (scroll j s) = scroll j (R.seed s) :=
  Prod.ext (R.fabric_scroll j s.1) rfl

/-! ## Smoothness, families -/

section Families

variable {P : Type*} [NormedAddCommGroup P] [NormedSpace ℝ P] {p : P} {k : ℕ∞ω}

/-- Composition lemma for smoothly varying rechart Jacobian. -/
theorem cd_fabric_of {A : P → Rechart} {g : P → Fabric} {u : P → V 4}
    (hj : ContDiffAt ℝ k (fun q => jacmat (A q).map (u q)) p)
    (hg : ContDiffAt ℝ k (fun q => g q ((A q).map (u q))) p) :
    ContDiffAt ℝ k (fun q => (A q).fabric (g q) (u q)) p := by
  simp only [fabric_apply]
  have hm := EAlg.mat.contDiff.comp_contDiffAt p hg
  exact EAlg.ten.contDiff.comp_contDiffAt p
    ((hj.matrix_transpose.matrix_mul hm).matrix_mul hj)

theorem cd_jac_map (hz : z ≠ 0) : ContDiffAt ℝ ∞ (jacmat R.map) z :=
  (R.cd_map hz).jacmat (by simp)

theorem cd_jac_neck {s : ℝ} (hs : s ∈ Ioo 0 1) (hz : z ≠ 0) :
    ContDiffAt ℝ ∞ (fun q : ℝ × V 4 => jacmat (neck q.1).map q.2) (s,z) := by
  have hf : ContDiffAt ℝ ∞ (fun q : ℝ × V 4 => fderiv ℝ (neck q.1).map q.2) (s,z) :=
    ContDiffAt.fderiv (f := fun q : ℝ × V 4 => (neck q.1).map) (n := ∞)
      ((cd_neck_map hs hz).comp ((s,z),z) (contDiffAt_fst.fst.prodMk contDiffAt_snd))
      contDiffAt_snd (by simp)
  refine contDiffAt_matrix.mpr fun i j => ?_
  exact contDiffAt_pi.mp (hf.clm_apply (contDiffAt_const (c := Pi.single j 1))) i

theorem cd_fabric_param {a : P → Fabric} (hk : k ≤ ∞) (hz : z ≠ 0)
    (hg : ContDiffAt ℝ k (fun q : P × V 4 => a q.1 q.2) (p,R.map z)) :
    ContDiffAt ℝ k (fun q : P × V 4 => R.fabric (a q.1) q.2) (p,z) :=
  have hj := ((R.cd_jac_map hz).of_le hk).comp (p,z) contDiffAt_snd
  have hm := ((R.cd_map hz).of_le hk).comp (p,z) contDiffAt_snd
  have he := hg.comp (p,z) (contDiffAt_fst.prodMk hm)
  cd_fabric_of (A := fun _ => R) (g := fun q => a q.1) (u := Prod.snd) hj he

theorem cd_fabric_neck {a : P → Fabric} {s : P → ℝ} (hk : k ≤ ∞) (hz : z ≠ 0)
    (hs : ContDiffAt ℝ k s p) (hs' : s p ∈ Ioo 0 1)
    (hg : ContDiffAt ℝ k (fun q : P × V 4 => a q.1 q.2) (p,(neck (s p)).map z)) :
    ContDiffAt ℝ k (fun q : P × V 4 => (neck (s q.1)).fabric (a q.1) q.2) (p,z) := by
  have h := (hs.comp (p,z) contDiffAt_fst).prodMk contDiffAt_snd
  have hj := ((cd_jac_neck hs' hz).of_le hk).comp (p,z) h
  have hm := ((cd_neck_map hs' hz).of_le hk).comp (p,z) h
  have he := hg.comp (p,z) (contDiffAt_fst.prodMk hm)
  exact cd_fabric_of (A := fun q => neck (s q.1)) (g := fun q => a q.1) (u := Prod.snd) hj he

theorem cd_fabric (hk : k ≤ ∞) (hz : z ≠ 0) (hg : ContDiffAt ℝ k g (R.map z)) :
    ContDiffAt ℝ k (R.fabric g) z :=
  cd_fabric_of (A := fun _ => R) (g := fun _ => g) (u := id)
    ((R.cd_jac_map hz).of_le hk) (hg.comp z ((R.cd_map hz).of_le hk))

theorem isCd (hg : IsCd k g) (hk : k ≤ ∞ := by first | decide | simp) : IsCd k (R.fabric g) where
  at_zero := R.fabric_at_zero hg.at_zero
  contDiffAt hz := R.cd_fabric hk hz (hg.contDiffAt (R.map_ne_zero hz))

end Families

/-! ## Chamber formulas -/

private theorem back_of (c : Ch) {φ : V 4 → V 4} (hm : ∀ z, R.map (place c z) = place c (φ z))
    (hφ : ContDiff ℝ ∞ φ) (ht : ∀ z, φ z 0 = z 0) (g : Fabric) (z : V 4) :
    back c (R.fabric g) z = pull (back c g (φ z)) (jacmat φ z) := by
  have hc := (contDiff_place c).differentiable (by simp)
  have he : jacmat R.map (place c z) * jacmat (place c) z =
      jacmat (place c) (φ z) * jacmat φ z := by
    rw [← jacmat_comp (R.diff_map (place_ne c z)) (hc z),
      ← jacmat_comp (hc (φ z)) (hφ.differentiable (by simp) z),
      show R.map ∘ place c = place c ∘ φ from funext hm]
  rw [back, back, met_fabric, ← pull_mul, ← pull_mul, frame, frame,
    Matrix.mul_smul, Matrix.smul_mul, he, hm, scaleLog, scaleLog, ht]

theorem ge_fabric_apply (g : Fabric) (z : V 4) :
    ge (R.fabric g) z = pull (ge g (R.onE z)) (jacmat R.onE z) :=
  R.back_of .e R.map_ofE R.cd_onE R.onE_time g z

theorem gd_fabric_apply (g : Fabric) (z : V 4) :
    gd (R.fabric g) z = pull (gd g (R.onD z)) (jacmat R.onD z) :=
  R.back_of .d R.map_ofD R.cd_onD R.onD_time g z

theorem ge_fabric (g : Fabric) :
    ge (R.fabric g) = Coord.pullback R.onE (ge g) :=
  funext (R.ge_fabric_apply g)

theorem gd_fabric (g : Fabric) :
    gd (R.fabric g) = Coord.pullback R.onD (gd g) :=
  funext (R.gd_fabric_apply g)

open World

private theorem half : radiusAt (1/2) ≤ 0.145 := radiusAt_half.le.trans (by norm_num)

theorem fabric_ofI (g : Fabric) (hz : rad (sp z) < 0.145) :
    R.fabric g (ofI z) = g (ofI z) :=
  R.fabric_left g (ofI_ne z) (lt_of_not_ge ((le_lat_ofI half).not.mpr hz.not_ge))

theorem fabric_ofE (g : Fabric) (hz : rad (sp z) < 0.145) :
    R.fabric g (ofE z) = g (ofE z) :=
  R.fabric_left g (ofE_ne z) (lt_of_not_ge ((le_lat_ofE half).not.mpr hz.not_ge))

theorem gi_fabric (g : Fabric) (hz : rad (sp z) < 0.145) :
    gi (R.fabric g) z = gi g z := by
  simp only [gi, back, place, met, R.fabric_ofI g hz]

theorem ge_fabric_left (g : Fabric) (hz : rad (sp z) < 0.145) :
    ge (R.fabric g) z = ge g z := by
  simp only [ge, back, place, met, R.fabric_ofE g hz]

/-! ## Radial faces -/

theorem diff_onE (z : V 4) : DifferentiableAt ℝ R.onE z :=
  R.cd_onE.differentiable (by simp) z

theorem det_onE (z : V 4) : (jacmat R.onE z).det ≠ 0 :=
  det_ne_zero_of_left_inverse (jac_linv R.symm_onE_onE (R.diff_onE z) (R.symm.diff_onE _))

theorem jac_onE_time (z v : V 4) : (jacmat R.onE z *ᵥ v) 0 = v 0 := by
  rw [jacmat_mulVec, fderiv_onE, tx_zero]

private theorem grad_rad_pull (hz : sp z ≠ 0) :
    (jacmat R.onE z)ᵀ *ᵥ grad (fun y => rad (sp y)) (R.onE z) =
      deriv R.r (rad (sp z)) • grad (fun y => rad (sp y)) z := by
  let f : V 4 → ℝ := fun y => rad (sp y)
  have df {w} (hw : sp w ≠ 0) : DifferentiableAt ℝ f w :=
    (differentiableAt_rad hw).comp w (spCLM 3).differentiableAt
  have hh : sp (R.onE z) ≠ 0 := by simpa
  have e : f ∘ R.onE = R.r ∘ f := funext fun w => by simp [f]
  change _ = deriv R.r (f z) • grad f z
  rw [← grad_comp_deriv (R.cd_r.differentiable (by simp) _) (df hz)]
  change _ = grad (R.r ∘ f) z
  rw [← e]
  funext i
  rw [← dotProduct_single_one (_ *ᵥ _) i, transpose_mulVec_dot, grad_dot, jacmat_mulVec,
    grad, pd, fderiv_comp z (df hh) (R.diff_onE z)]
  rfl

theorem radialAt (g : Fabric) (z : V 4) :
    Geometry.RadialAt (ge (R.fabric g)) z ↔ Geometry.RadialAt (ge g) (R.onE z) := by
  unfold Geometry.RadialAt
  by_cases h : sp z = 0
  · have hz : rad (sp z) < 0.145 := by rw [h, rad_zero]; norm_num
    rw [ge_fabric_left _ _ hz, onE_left _ hz.le]
  · rw [ge_fabric_apply, Cone.ofSlice_pull _ (fun v => by rw [R.jac_onE_time]),
      ← Cone.temporal_smul_iff _ (R.deriv_r_pos (rad (sp z))), ← R.grad_rad_pull h,
      Cone.pull_temporal _ (R.det_onE z)]

theorem radial (g : Fabric) (r : ℝ) :
    Geometry.Radial (ge (R.fabric g)) r ↔ Geometry.Radial (ge g) (R.r r) := by
  constructor
  · intro h z hz
    have h' : rad (sp (R.symm.onE z)) = r := by rw [sp_onE, rad_space, hz, symm_r_r]
    have := (R.radialAt g _).mp (h _ h')
    rwa [onE_symm_onE] at this
  · intro h z hz
    exact (R.radialAt g z).mpr (h _ (by rw [sp_onE, rad_space, hz]))

/-! ## The base conditions -/

theorem rear_face (hg : Good g) (hz : 0.145 < rad (sp z)) :
    (ori .e g z).temporal (tx 0 (sp z)) ↔ Geometry.RadialAt (ge g) z := by
  have e : ori .e g z = Cone.ofSlice (ge g z) :=
    ((hg.cone _ _).slice_eq (hg.temporal_e (half.trans_lt hz))).symm
  have h : sp z ≠ 0 := rad_pos_iff.mp (lt_trans (by norm_num) hz)
  rw [e, ← rising_rad h, Geometry.RadialAt]
  simp only [Cone.temporal, grad_dot, Rising]

theorem ori_i (g : Fabric) (hz : rad (sp z) < 0.145) :
    ori .i (R.fabric g) z = ori .i g z := by
  simp only [ori, place, met, R.fabric_ofI g hz]

theorem ori_e (g : Fabric) (hz : rad (sp z) < 0.145) :
    ori .e (R.fabric g) z = ori .e g z := by
  simp only [ori, place, met, R.fabric_ofE g hz]

theorem base_of_parts (hg : Good g)
    (hi : ∀ z, rad (sp z) ≤ 0.14 → (ori .i g z).temporal (Pi.single 0 1))
    (he : ∀ z, rad (sp z) ∈ Icc 0.112 0.14 → (ori .e g z).temporal (Pi.single 0 1))
    (hr : ∀ r ∈ Icc 0.182 0.203, Geometry.Radial (ge (R.fabric g)) r) :
    Cyl.Base (R.fabric g) where
  good := R.good hg
  tau z h := by
    rw [R.ori_i g (h.trans_lt (by norm_num))]
    exact hi z h
  t z h := by
    rw [R.ori_e g (h.2.trans_lt (by norm_num))]
    exact he z h
  rear z h := by
    rw [rear_face (R.good hg) (lt_of_lt_of_le (by norm_num) h.1)]
    exact hr _ h z rfl

theorem base_of (hg : Cyl.Base g)
    (hr : ∀ r ∈ Icc 0.182 0.203, Geometry.Radial (ge (R.fabric g)) r) :
    Cyl.Base (R.fabric g) :=
  R.base_of_parts hg.good hg.tau hg.t hr

theorem base (hg : Cyl.Base g)
    (hr : ∀ r ∈ Icc 0.182 0.203, Geometry.Radial (ge g) (R.r r)) :
    Cyl.Base (R.fabric g) :=
  R.base_of hg fun r h => (R.radial g r).mpr (hr r h)

end
end

end OAI.MathematicalPhysics.VacuumCollapse.SmoothBranching.Sphere.Rechart
