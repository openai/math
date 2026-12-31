module

public import OAI.MathematicalPhysics.VacuumCollapse.SmoothBranching.ADS.Dia.Proof
public import OAI.MathematicalPhysics.VacuumCollapse.SmoothBranching.ManSphereAreaStereo

/-!
# The wall of the diamond; volume

Specialization of the diamond formulas to the wall. Also integration
formulas, on both the disk and wall models.
-/

namespace OAI.MathematicalPhysics.VacuumCollapse.SmoothBranching.ADS.Dia

set_option autoImplicit false

@[expose] public section
noncomputable section

section
namespace Proof

open Matrix Set Filter
open scoped Real Topology ContDiff Matrix.Norms.Elementwise

/-! ## On the wall -/

lemma pack_wall {v : V 4} {t} {u} (h : imQ v = u) (k : v 3 = t) :
    v = packQ u t := by
  subst u t
  funext i; fin_cases i <;> rfl

lemma dcoord_cylMap (p : cyl) : dcoord (cylMap p) = packQ (wallMap p) 0 := by
  refine pack_wall rfl ?_
  change _ * defZ (cylMap p) = 0
  rw [defZ_cylMap, mul_zero]

lemma valid_wall (Y : V 3) : valid (packQ Y 0) :=
  valid_of_nonneg (show (0:ℝ) ≤ 0 by rfl)

section
variable [Hyp.RealAPI]

lemma dembed_wall (Y : V 3) : dembed (packQ Y 0) = cylMap (wallEmbed Y) := by
  let x := dembed (packQ Y 0)
  have h : defZ x = 0 :=
    (defZ_dembed (valid_wall Y)).trans (mul_zero _)
  have k := rad_eq_one.mp (defZ_zero.mp h)
  change x = tx (x 0) (sph.toSph (sp x)).1
  rw [val_toSph k, tx_sp]

lemma factor_wallMap {p} (hp : wallScale p ≠ 0) :
    factor (packQ (wallMap p) 0) = |wallScale p| := by
  rw [← dcoord_cylMap]
  exact factor_dcoord hp

lemma wallScale_wallEmbed (Y) :
    wallScale (wallEmbed Y) = factor (packQ Y 0) := by
  rw [wallScale, ← dembed_wall, dscale_dembed (valid_wall Y)]

lemma wallMap_wallEmbed (Y) : wallMap (wallEmbed Y) = Y := by
  rw [wallMap, ← dembed_wall, dcoord_dembed (valid_wall Y), imQ_packQ]

lemma wallEmbed_wallMap {p} (hp : 0 < wallScale p) (ht : |p.1| ≤ π) :
    wallEmbed (wallMap p) = p := by
  apply injective_cylMap
  rw [← dembed_wall, ← dcoord_cylMap]
  exact dembed_dcoord hp ht

end

lemma cylMap_wind (p) : cylMap (wallWind p) = wind (cylMap p) := by
  rw [wind, cylMap, cylMap, sp_tx]
  rfl

lemma imQ_mirror (v) : imQ (mirror *ᵥ v) = imQ v := by
  funext i
  simp only [imQ, mirror, mulVec_diagonal]
  have h : arr4 (1:ℝ) 1 1 (-1) i.castSucc = 1 := by fin_cases i <;> rfl
  rw [h, one_mul]

lemma wallScale_wind (p) : wallScale (wallWind p) = - wallScale p := by
  rw [wallScale, cylMap_wind, dscale_wind]
  rfl

lemma wallMap_wind (p) : wallMap (wallWind p) = wallMap p := by
  rw [wallMap, cylMap_wind, dcoord_wind, imQ_mirror]
  rfl

lemma cd_cyl_iff {m : ℕ} {M : Mfd m} {g : M → cyl} {k} {x} :
    CdAt M cyl k g x ↔ CmAt M k (cylMap ∘ g) x := by
  refine ⟨fun h => (cd_cylMap.cdAt.cmAt).comp x h, fun h => ?_⟩
  have s : CmAt M k (sph.incl ∘ (Prod.snd ∘ g)) x := by
    simpa only [Function.comp_def, cylMap, sp_tx] using! h.postcomp contDiff_sp.contDiffAt
  exact (CmAt.cdAt line (h.apply 0)).prodMk (sph.cdAt_iff_cm_incl.mpr s)

lemma cd_wallEmbed [Hyp.RealAPI] : Cd (flat 3) cyl ∞ wallEmbed := by
  intro x
  rw [cd_cyl_iff, cmAt_flat_iff, ← show _ = cylMap ∘ wallEmbed from funext dembed_wall]
  have h : ContDiff ℝ ∞ (fun x : V 3 => packQ x 0) := by
    rw [contDiff_pi]; intro i; fin_cases i <;> simp [packQ] <;> fun_prop
  change ContDiffAt ℝ ∞ (dembed ∘ fun x => packQ x 0) x
  exact (contDiffAt_dembed (valid_wall _)).comp x h.contDiffAt

def F (p : cyl) := Collar.frame 0 p.2.1
def L (p : cyl) := collarLor 0 p.1 p.2.1

lemma y0 : |(0 : ℝ)| < 2 := by norm_num
lemma rad0 : Collar.rad (0:ℝ) = 1 := by norm_num [Collar.rad]
lemma slope0 : Collar.slope (0:ℝ) = -1 := by norm_num [Collar.slope]

lemma pt0 (p : cyl) : Collar.pt 0 p.1 p.2.1 = cylMap p := by
  rw [Collar.pt, rad0, one_smul]
  rfl

lemma L_eq (p : cyl) : L p = dlor (cylMap p) * F p := by
  rw [L, collarLor, pt0, F]

lemma contDiff_frame : ContDiff ℝ ∞ (Collar.frame (0:ℝ)) := by
  rw [contDiff_matrix]; intro i j
  cases i using Fin.cases <;> cases j using Fin.cases <;>
    simp only [Collar.frame, Collar.block_zero, Collar.block_succ, Collar.put_zero,
      Collar.put_succ, Matrix.smul_apply, Pi.smul_apply, Collar.proj, Matrix.sub_apply, Collar.nn,
      vecMulVec_apply] <;> fun_prop

lemma cmAt_F (p) : CmAt cyl ∞ F p := by
  have he : (fun p : cyl => p.2.1) = sp ∘ cylMap := funext fun p => (sp_tx ..).symm
  exact (show CmAt cyl ∞ (fun p : cyl => p.2.1) p by
    rw [he]; exact cd_cylMap.cdAt.cmAt.postcomp contDiff_sp.contDiffAt).postcomp
      contDiff_frame.contDiffAt

section
variable [Hyp.RealAPI]

lemma cm_wallScale : Cm cyl ∞ wallScale :=
  fun _ => cd_cylMap.cdAt.cmAt.postcomp contDiff_dscale.contDiffAt

lemma cmAt_wallMap {p} (hp : wallScale p ≠ 0) : CmAt cyl ∞ wallMap p :=
  cmAt_pi.mpr fun i => (cd_cylMap.cdAt.cmAt.postcomp
    (contDiffAt_dcoord hp)).apply i.castSucc

lemma cmAt_L [Hyp.API] {p} (hp : wallScale p ≠ 0) : CmAt cyl ∞ L p := by
  rw [funext L_eq]
  exact (cd_cylMap.cdAt.cmAt.postcomp (contDiffAt_dlor hp)).matrix_mul (cmAt_F p)

lemma cmAt_wallLor [Hyp.API] {p} (hp : wallScale p ≠ 0) : CmAt cyl ∞ wallLor p :=
  cmAt_matrix.mpr fun i j => cmAt_matrix.mp (cmAt_L hp) i.castSucc j.succ

end

/-! ## Frame at the wall -/

lemma sph_wall (p : cyl) : sph.factor (sp (cylMap p)) = 1 :=
  sub_eq_zero.mp (defZ_cylMap p)

lemma sp_wall (p : cyl) : sp (cylMap p) = p.2.1 := sp_tx ..

lemma F_mul (p : cyl) (t) (v) :
    F p *ᵥ tx t v = tx (p.2.1 ⬝ᵥ v) (-t • p.2.1 + Collar.proj p.2.1 *ᵥ v) := by
  change Collar.frame _ _ *ᵥ Collar.put _ _ = Collar.put _ _
  rw [Collar.frame, rad0, slope0, one_smul, Collar.block_mulVec, zero_mul, zero_add,
    smul_smul, mul_neg_one]

lemma proj_mul (w v : V 3) : Collar.proj w *ᵥ v = v - (w ⬝ᵥ v) • w := by
  rw [Collar.proj, Collar.nn, sub_mulVec, one_mulVec, vecMulVec_mulVec]
  rw [op_smul_eq_smul]

lemma F_depth (p : cyl) (t) (v) : - (p.2.1 ⬝ᵥ sp (F p *ᵥ tx t v)) = t := by
  rw [F_mul, sp_tx, proj_mul, dotProduct_add, dotProduct_sub,
    dotProduct_smul, dotProduct_smul, p.2.2]
  simp

section
variable [Hyp.RealAPI]

lemma dlor_last {p} (hp : wallScale p ≠ 0) (v) :
    (dlor (cylMap p) *ᵥ v) 3 = - (p.2.1 ⬝ᵥ sp v) := by
  let x := cylMap p
  have hn : dscale x ≠ 0 := hp
  have hz := jac_defZ (cylMap p) v
  rw [jac_mulVec, sph_wall, one_pow, sp_wall, one_mul] at hz
  change fderiv ℝ defZ x v = _ at hz
  apply mul_left_cancel₀ (inv_ne_zero hn)
  change ((dscale x)⁻¹ • (dlor x *ᵥ v)) 3 = _
  rw [← smul_mulVec, ← jac_dcoord hn, jacmat_mulVec]
  let proj : V 4 →L[ℝ] ℝ := ContinuousLinearMap.proj 3
  have he : fderiv ℝ (proj ∘ dcoord) x v = fderiv ℝ dcoord x v 3 := by
    rw [fderiv_comp x proj.differentiableAt
      ((contDiffAt_dcoord hn).differentiableAt (by decide)), proj.fderiv]
    rfl
  rw [← he]
  change fderiv ℝ (fun y => (dscale y)⁻¹ * defZ y) x v = _
  have zd : DifferentiableAt ℝ defZ x :=
    (cmAt_flat_iff.mp (cd_defZ 1).cdAt.cmAt).differentiableAt one_ne_zero
  rw [fderiv_fun_mul (c := fun y => (dscale y)⁻¹)
    ((contDiff_dscale.differentiable (by decide) x).inv hn) zd,
    show defZ x = 0 from defZ_cylMap _, zero_smul, add_zero,
    _root_.smul_apply, hz, smul_eq_mul]

lemma L_last {p} (hp : wallScale p ≠ 0) (t v) :
    (L p *ᵥ tx t v) 3 = t := by
  rw [L_eq, ← mulVec_mulVec, dlor_last hp, F_depth]

lemma L_first {p} (hp : wallScale p ≠ 0) (i : Fin 3) :
    L p i.castSucc 0 = 0 := by
  have hk : dscale (Collar.pt 0 p.1 p.2.1) ≠ 0 := (pt0 p).symm ▸ hp
  have h := collarLor_neg y0 p.2.2 hk
  rw [neg_zero] at h
  change L p = mirror * L p * radial at h
  have e := congrArg (fun A => A i.castSucc 0) h
  rw [mirror, radial, mul_diagonal, diagonal_mul,
    show arr4 (1:ℝ) 1 1 (-1) i.castSucc = 1 from by fin_cases i <;> rfl,
    one_mul, show arr4 (-1:ℝ) 1 1 1 0 = -1 from rfl, mul_neg_one] at e
  linarith only [e]

lemma collarLor_wall {p} (hp : wallScale p ≠ 0) (t v) :
    collarLor 0 p.1 p.2.1 *ᵥ tx t v = packQ (wallLor p *ᵥ v) t := by
  refine pack_wall ?_ (L_last hp t v)
  funext i
  change L p i.castSucc ⬝ᵥ tx t v = _
  rw [dotProduct, Fin.sum_univ_succ, L_first hp, zero_mul, zero_add]
  simp only [tx_succ]
  rfl

end

lemma L_tx [Hyp.RealAPI] {p} (hp : wallScale p ≠ 0) (t v) :
    L p *ᵥ tx t v = packQ (wallLor p *ᵥ v) t := collarLor_wall hp t v

lemma wall_eta (v u : V 3) :
    packQ v 0 ⬝ᵥ ESU.eta *ᵥ packQ u 0 = v ⬝ᵥ wallEta *ᵥ u := by
  simp [ESU.eta, dotProduct, Fin.sum_univ_four, Fin.sum_univ_three, mulVec_diagonal, wallEta,
    vecT, packQ]

section
variable [Hyp.RealAPI] [Hyp.API] [Collar.Theory]

lemma det_L {p} (hp : wallScale p ≠ 0) : (L p).det = 1 := by
  rw [L_eq, det_mul, det_dlor hp, sph_wall, F, Collar.det_frame 0 p.2.2,
    slope0, rad0]
  norm_num

lemma det_wallLor {p} (hp : wallScale p ≠ 0) : (wallLor p).det = -1 := by
  have h : L p (Fin.last 3) 0 = 1 := by
    have u := L_last hp 1 0
    rw [show tx (1 : ℝ) (0 : V 3) = Pi.single 0 1 by
      funext i; cases i using Fin.cases <;> simp, mulVec_single_one] at u
    exact u
  have e := det_L hp
  rw [det_succ_column_zero, Fin.sum_univ_castSucc, h, Fin.succAbove_last] at e
  simp only [L_first hp, mul_zero, zero_mul, Finset.sum_const_zero, zero_add, mul_one] at e
  change (-1:ℝ)^3 * (wallLor p).det = 1 at e
  linarith only [e]

lemma L_eta {p} (hp : wallScale p ≠ 0) :
    (L p)ᵀ * ESU.eta * L p = Collar.border (Collar.tang 0 p.2.1) := by
  rw [L_eq, transpose_mul]
  rw [mul_assoc _ _ ESU.eta, ← mul_assoc, mul_assoc _ _ (dlor _),
    dlor_orth hp]
  have h := Collar.col_metric y0 p.2.2 p.1
  rw [pt0, show Collar.co (0 : ℝ) = 1 by norm_num [Collar.co],
    one_pow, one_smul] at h
  exact h

lemma wallLor_orth {p} (hp : wallScale p ≠ 0) :
    (wallLor p)ᵀ * wallEta * wallLor p = Collar.tang 0 p.2.1 := by
  suffices ∀ v u, bil ((wallLor p)ᵀ * wallEta * wallLor p) v u =
      bil (Collar.tang 0 p.2.1) v u by
    ext i j; exact (bil_single _ _ _).symm.trans ((this ..).trans (bil_single ..))
  intro v u
  rw [bil, mul_assoc, ← mulVec_mulVec, ← mulVec_mulVec, dotProduct_mulVec,
    vecMul_transpose, ← wall_eta, ← L_tx hp, ← L_tx hp,
    ← vecMul_transpose, ← dotProduct_mulVec, mulVec_mulVec, mulVec_mulVec,
    L_eta hp]
  rw [Collar.border]
  change Collar.put 0 v ⬝ᵥ _ *ᵥ Collar.put 0 u = _
  rw [Collar.block_mulVec, Collar.dot_put, zero_mul, zero_add, zero_smul, zero_add]
  rfl

end

lemma F_wind (p t v) :
    F (wallWind p) *ᵥ tx t (-v) = windJac *ᵥ F p *ᵥ tx t v := by
  rw [F_mul, F_mul, windJac_mul, proj_mul, proj_mul,
    show (wallWind p).2.1 = -p.2.1 from rfl]
  simp only [neg_dotProduct, dotProduct_neg, neg_neg, smul_neg]
  congr 1
  abel

lemma wallLor_wind [Hyp.RealAPI] {p} (hp : wallScale p ≠ 0) : wallLor (wallWind p) = wallLor p := by
  have hp' : wallScale (wallWind p) ≠ 0 := by rw [wallScale_wind]; exact neg_ne_zero.mpr hp
  apply ext_of_mulVec_single
  intro j
  let v : V 3 := Pi.single j 1
  have h := L_tx hp' 0 (-v)
  rw [L_eq, cylMap_wind, ← mulVec_mulVec, F_wind,
    mulVec_mulVec _ _ windJac, dlor_wind hp, neg_mulVec, ← mulVec_mulVec,
    mulVec_mulVec _ (dlor _), ← L_eq, L_tx hp,
    mulVec_neg] at h
  have k := congrArg imQ h
  rw [show ∀ x : V 4, imQ (-x) = -imQ x from fun _ => rfl, imQ_mirror,
    imQ_packQ, imQ_packQ] at k
  exact neg_inj.mp k.symm

section
variable [Collar.Theory]

lemma wallCo_mul (p : cyl) (v : V 3) :
    Collar.frame 0 p.2.1 *ᵥ tx 0 (wallCo p *ᵥ v) =
      jac cyl (flat 4) cylMap p *ᵥ v := by
  let J := jac cyl (flat 4) cylMap p
  let z := (Collar.invFrame 0 p.2.1 * J) *ᵥ v
  have hz : F p *ᵥ z = J *ᵥ v := by
    rw [F]
    dsimp only [z]
    rw [mulVec_mulVec, ← Matrix.mul_assoc, Collar.frame_invFrame y0 p.2.2, Matrix.one_mul]
  have n : z 0 = 0 := by
    rw [← F_depth p (z 0) (sp z), tx_sp, hz]
    dsimp only [J]
    rw [jac_cylMap, sp_tx, neg_eq_zero]
    exact sph.dot_frame ..
  change F p *ᵥ tx 0 (sp z) = _
  rw [← n, tx_sp]
  exact hz

lemma det_wallCo_ne (p) : (wallCo p).det ≠ 0 := by
  rw [← isUnit_iff_ne_zero, ← Matrix.isUnit_iff_isUnit_det, ← mulVec_injective_iff_isUnit]
  intro u v e
  have h : (pull (bg (cylMap p)) (jac cyl (flat 4) cylMap p)).det ≠ 0 :=
    (sliced_cylMetric p).det_ne
  exact Wall.injective_of_pull h (by rw [← wallCo_mul, ← wallCo_mul, e])

variable [Hyp.RealAPI]

lemma jac_wallMap {p} (hp : wallScale p ≠ 0) :
    jac cyl (flat 3) wallMap p = (wallScale p)⁻¹ • (wallLor p * wallCo p) := by
  apply ext_of_mulVec_single
  suffices ∀ v, jac cyl (flat 3) wallMap p *ᵥ v =
      ((wallScale p)⁻¹ • (wallLor p * wallCo p)) *ᵥ v from fun i => this _
  intro v
  let B : V 4 →L[ℝ] V 3 := LinearMap.toContinuousLinearMap
    ⟨⟨imQ, fun _ _ => rfl⟩, fun _ _ => rfl⟩
  have hb : Cd (flat 4) (flat 3) 1 B :=
    fun _ => (cmAt_flat_iff.mpr B.contDiff.contDiffAt).cdAt _
  have hd := cdAt_dcoord hp
  change jac cyl (flat 3) (B ∘ (dcoord ∘ cylMap)) p *ᵥ v = _
  rw [jac_comp p hb.cdAt (hd.comp p cd_cylMap.cdAt), jac_comp p hd cd_cylMap.cdAt,
    ← jacmat_eq_jac, ← jacmat_eq_jac, ← mulVec_mulVec, jacmat_mulVec, B.fderiv,
    ← mulVec_mulVec, jac_dcoord hp, smul_mulVec, smul_mulVec,
    map_smul, ← wallCo_mul, mulVec_mulVec]
  change _ • imQ ((dlor _ * F p) *ᵥ _) = _
  rw [← L_eq, L_tx hp, imQ_packQ, mulVec_mulVec]
  rfl

end

/-! ## Size -/

lemma ortho_norm {n} (M : Mat n n) (h : Mᵀ * M = 1) : ‖M‖ ≤ 1 := by
  refine (Matrix.norm_le_iff zero_le_one).mpr fun i j => ?_
  apply (sq_le_sq.mp ?_).trans_eq (abs_one : |(1:ℝ)| = 1)
  rw [one_pow, ← one_apply_eq (n := Fin n) j, ← h, mul_apply, sq]
  exact Finset.single_le_sum (fun x _ => mul_self_nonneg (M x j)) (Finset.mem_univ i)

lemma mul_bound {n} {M N : Mat n n} {a b} (ha : ‖M‖ ≤ a) (hb : ‖N‖ ≤ b) :
    ‖M * N‖ ≤ n * (a * b) := by
  have h := (norm_nonneg _).trans ha
  have k := (norm_nonneg _).trans hb
  refine (Matrix.norm_le_iff (by positivity)).mpr fun i j => ?_
  rw [mul_apply]
  refine (norm_sum_le ..).trans ?_
  simpa using (Finset.sum_le_sum (s := Finset.univ) fun x _ =>
    show ‖M i x * N x j‖ ≤ a * b from (norm_mul_le ..).trans
      (mul_le_mul (M.norm_entry_le_entrywise_sup_norm.trans ha)
        (N.norm_entry_le_entrywise_sup_norm.trans hb) (norm_nonneg _) h))

lemma tang_orth (p : cyl) :
    (Collar.tang 0 p.2.1)ᵀ * Collar.tang 0 p.2.1 = 1 := by
  simp [Collar.tang, Collar.co, Collar.proj, Collar.nn]

  simp only [add_mul, sub_mul, neg_mul, one_mul, mul_add, mul_sub, mul_neg, mul_one,
    vecMulVec_mul_vecMulVec, p.2.2, one_smul]
  abel

lemma F_orth [Collar.Theory] (p : cyl) : (F p)ᵀ * F p = 1 := by
  rw [F, ← Collar.invFrame_frame y0 p.2.2]
  congr 1
  simp [Collar.frame, Collar.invFrame, slope0, rad0, Collar.block_transpose,
    Collar.proj, Collar.nn]

lemma co_orth [Hyp.API] (p : cyl) :
    (Hyp.coframe (cylMap p))ᵀ * Hyp.coframe (cylMap p) = 1 := by
  rw [Hyp.coframe, show Collar.factor (Collar.tail (cylMap p)) = 1 from sph_wall p,
    one_smul, Collar.border_transpose,
    Collar.border_mul, Hyp.axes_t_mul, Collar.border_one]

lemma norm_pack (v : V 3) : ‖packQ v 0‖ ≤ ‖v‖ := by
  refine (pi_norm_le_iff_of_nonneg (norm_nonneg v)).mpr fun i => ?_
  cases i using Fin.lastCases with
  | last => change ‖(0:ℝ)‖ ≤ _; simp
  | cast i =>
    change ‖imQ (packQ v 0) i‖ ≤ _
    rw [imQ_packQ]
    exact norm_le_pi_norm v i

lemma wallLor_bound [Hyp.API] [Hyp.RealAPI] [Collar.Theory] {p} (hp : wallScale p ≠ 0) :
    ‖wallLor p‖ + ‖(wallLor p)⁻¹‖ ≤ 1000 * (1 + ‖wallMap p‖) := by
  have h : ‖wallLor p‖ ≤ 16 * (1 + ‖wallMap p‖) := by
    have h := lor_bound true (ESU.stereo.symm (cylMap p))
    rw [coord_stereo, dcoord_cylMap] at h
    have h' := h.trans (add_le_add le_rfl (norm_pack _))
    have k := mul_bound (mul_bound h' (ortho_norm _ (co_orth p))) (ortho_norm _ (F_orth p))
    rw [← dlor, ← L_eq, mul_one, mul_one, ← mul_assoc] at k
    norm_num at k
    refine (Matrix.norm_le_iff (by positivity)).mpr fun i j =>
      (show ‖L p i.castSucc j.succ‖ ≤ _ from (L p).norm_entry_le_entrywise_sup_norm.trans k)
  have t := ortho_norm _ (tang_orth p)
  have b : ‖wallEta‖ ≤ 1 := by
    rw [wallEta, norm_diagonal]
    refine (pi_norm_le_iff_of_nonneg zero_le_one).mpr fun i => ?_
    fin_cases i <;> simp
  rw [Matrix.inv_eq_left_inv (B := (Collar.tang 0 p.2.1)ᵀ * ((wallLor p)ᵀ * wallEta))
    (by rw [mul_assoc, wallLor_orth hp, tang_orth])]
  rw [← norm_transpose] at t
  refine (add_le_add h (mul_bound t (mul_bound ((norm_transpose _).le.trans h) b))).trans ?_
  push_cast
  linarith only [norm_nonneg (wallMap p)]

open MeasureTheory

/-! ## Twice the principal cell

The slab is two half-slabs with the same integral by winding. A
principal cell instead cuts a half-slab by the diamond horizon
(`scale = 0`), winding just the negative side back.
-/

variable {E : Type} [NormedAddCommGroup E] [NormedSpace ℝ E]

section
variable {X : Type} [MeasurableSpace X] {μ : Measure X}
  {f : X → E} {w : X → X} {t s : X → ℝ} {A : Set X}

lemma transfer (mp : MeasurePreserving w μ μ) {u v : Set X} (hv : MeasurableSet v)
    (hi : IntegrableOn f v μ) (hu : w ⁻¹' v = u) (he : u.EqOn (f ∘ w) f) :
    IntegrableOn f u μ ∧ (∫ x in u, f x ∂μ) = ∫ x in v, f x ∂μ := by
  subst u
  have mu := hv.preimage mp.measurable
  have k := mp.restrict_preimage hv
  have h : IntegrableOn (f ∘ w) (w ⁻¹' v) μ :=
    (k.integrable_comp hi.1).mpr hi
  refine ⟨h.congr_fun he mu, (setIntegral_congr_fun mu he.symm).trans ?_⟩
  rw [← k.map_eq, integral_map k.measurable.aemeasurable (by rw [k.map_eq]; exact hi.1)]
  rfl

def window (A : Set X) (t : X → ℝ) : Set X := {x | t x ∈ Ioc 0 (2*π) ∧ x ∈ A}
def cell (A : Set X) (t s : X → ℝ) : Set X :=
  {x | 0 < s x ∧ t x ∈ Ioc (-π) π ∧ x ∈ A}

lemma twice (mp : MeasurePreserving w μ μ) (ma : MeasurableSet A)
    (mt : Measurable t) (ms : Measurable s)
    (wa : ∀ x, w x ∈ A ↔ x ∈ A) (wt : ∀ x, t (w x) = t x + π)
    (ws : ∀ x, s (w x) = -s x) (ae : ∀ᵐ x ∂μ, s x ≠ 0)
    (hi : IntegrableOn f (window A t) μ)
    (hw : ∀ x ∈ A, f (w x) = f x) :
    IntegrableOn f (cell A t s) μ ∧
    (∫ x in window A t, f x ∂μ) = (2 : ℝ) • ∫ x in cell A t s, f x ∂μ := by
  let b := t ⁻¹' Ioc 0 π ∩ A
  let c := t ⁻¹' Ioc π (2*π) ∩ A
  have pi2 : π ≤ 2 * π := by linarith [Real.pi_pos]
  have split : window A t = b ∪ c := by
    dsimp only [b,c]
    rw [← union_inter_distrib_right, ← preimage_union, Ioc_union_Ioc_eq_Ioc Real.pi_pos.le pi2]
    rfl
  rw [split] at hi ⊢
  have mb : MeasurableSet b := (measurableSet_Ioc.preimage mt).inter ma
  have mc : MeasurableSet c := (measurableSet_Ioc.preimage mt).inter ma
  have ic := hi.mono_set (subset_union_right (s := b))
  have wc : w ⁻¹' c = b := by
    ext x
    simp only [c, b, mem_preimage, mem_inter_iff, mem_Ioc, wt, wa, two_mul,
      add_le_add_iff_right, lt_add_iff_pos_left]
  obtain ⟨ib, bc⟩ := transfer mp mc ic wc (fun x hx => hw x hx.2)
  rw [setIntegral_union
    (disjoint_left.mpr fun _ hb hc => hc.1.1.not_ge hb.1.2) mc ib ic, ← bc]

  let pos := s ⁻¹' Ioi 0
  let neg := s ⁻¹' Iio 0
  let pre := t ⁻¹' Ioc (-π) 0 ∩ A
  have split : cell A t s = pos ∩ pre ∪ pos ∩ b := by
    dsimp only [pre,b]
    rw [← inter_union_distrib_left, ← union_inter_distrib_right, ← preimage_union,
      Ioc_union_Ioc_eq_Ioc (neg_nonpos.mpr Real.pi_pos.le) Real.pi_pos.le]
    rfl
  have split' : b =ᵐ[μ] (neg ∩ b ∪ pos ∩ b : Set X) := ae.mono fun x ne =>
    propext ⟨fun h => ne.lt_or_gt.imp (⟨·, h⟩) (⟨·, h⟩), fun h => h.elim And.right And.right⟩
  have mbpos : MeasurableSet (pos ∩ b) := (measurableSet_Ioi.preimage ms).inter mb
  have mbneg : MeasurableSet (neg ∩ b) := (measurableSet_Iio.preimage ms).inter mb
  have ip : IntegrableOn f (pos ∩ b) μ := ib.mono_set inter_subset_right
  have ine : IntegrableOn f (neg ∩ b) μ := ib.mono_set inter_subset_right
  have wp : w ⁻¹' (neg ∩ b) = pos ∩ pre := by
    ext x; simp [neg, b, pos, pre, wt, ws, wa, neg_lt_iff_pos_add]
  obtain ⟨ipr, bp⟩ := transfer mp mbneg ine wp (fun x hx => hw x hx.2.2)
  have db : Disjoint (neg ∩ b) (pos ∩ b) :=
    disjoint_left.mpr fun _ hm hp => (show s _ < _ from hm.1).not_gt hp.1
  have dp : Disjoint (pos ∩ pre) (pos ∩ b) :=
    disjoint_left.mpr fun _ hm hp => hp.2.1.1.not_ge hm.2.1.2
  rw [split]
  refine ⟨ipr.union ip, ?_⟩
  rw [setIntegral_congr_set split', setIntegral_union db mbpos ine ip,
    setIntegral_union dp mbpos ipr ip, bp, two_smul ℝ]

end

lemma ae_cos (y : ℝ) : ∀ᵐ t : ℝ, Real.cos t ≠ y := by
  rw [ae_iff]
  simp only [not_not, ne_eq]
  apply Set.Countable.measure_zero
  rcases eq_empty_or_nonempty {t | Real.cos t = y} with h | ⟨u,hu⟩
  · exact h.symm ▸ countable_empty
  · apply ((countable_range fun k : ℤ => 2 * k * π + u).union
      (countable_range fun k : ℤ => 2 * k * π - u)).mono
    intro t ht
    obtain ⟨k, hk|hk⟩ := Real.cos_eq_cos_iff.mp
      (show Real.cos u = Real.cos t from Eq.trans hu (Eq.symm ht))
    · exact .inl ⟨k,hk.symm⟩
    · exact .inr ⟨k,hk.symm⟩

lemma ae_cos_prod {Y : Type} [MeasurableSpace Y] (ν : Measure Y) [SFinite ν]
    {q : Y → ℝ} (hq : Measurable q) :
    ∀ᵐ p ∂(volume.prod ν), Real.cos p.1 - q p.2 ≠ 0 := by
  simp only [sub_ne_zero]
  refine Measure.measurePreserving_swap.quasiMeasurePreserving.ae
    (p := fun p => Real.cos p.2 ≠ q p.1) ?_
  apply (Measure.ae_prod_iff_ae_ae
    (measurableSet_eq_fun measurable_snd.cos (hq.comp measurable_fst)).compl).mpr
  exact Eventually.of_forall fun x => ae_cos (q x)

/-! ## Disk volume -/

lemma vol_unpair :
    MeasurePreserving (fun x : V 4 => (x 0, sp x)) volume (volume.prod volume) := by
  exact volume_preserving_piFinSuccAbove (fun _ : Fin 4 => ℝ) 0

lemma vol_pair :
    MeasurePreserving (fun p => tx p.1 p.2 : ℝ × V 3 → V 4) (volume.prod volume) volume :=
  vol_unpair.symm ((txCLE 3).symm.toHomeomorph.toMeasurableEquiv)

lemma vol_wind : MeasurePreserving wind volume volume := by
  have m : MeasurePreserving Neg.neg (volume : Measure (V 3)) volume :=
    ⟨continuous_neg.measurable, by
      simpa using (volume : Measure (V 3)).map_addHaar_smul (by norm_num : (-1 : ℝ) ≠ 0)⟩
  exact vol_pair.comp (((measurePreserving_add_right volume π).prod m).comp vol_unpair)

lemma ae_dscale : ∀ᵐ x : V 4, dscale x ≠ 0 := by
  have m : Measurable (fun y : V 3 => sph.factor y * y 2) :=
    (sph.contDiff_factor 0).continuous.measurable.mul (measurable_pi_apply _)
  exact vol_unpair.quasiMeasurePreserving.ae (ae_cos_prod volume m)

section
variable [Hyp.RealAPI]

def inner : Set (V 4) := {x | 0 < defZ x}

lemma twice_disk {f : V 4 → E} (hi : IntegrableOn f slab)
    (hw : ∀ x, 0 < defZ x → f (wind x) = f x) :
    IntegrableOn f (cell inner (· 0) dscale) ∧
    (∫ x in slab, f x) = (2 : ℝ) • ∫ x in cell inner (· 0) dscale, f x :=
  twice vol_wind (measurableSet_lt measurable_const
    ((cd_defZ 0).continuous.measurable)) (measurable_pi_apply 0)
    contDiff_dscale.continuous.measurable
    (fun x => by simp [inner, defZ_wind]) (fun _ => rfl)
    dscale_wind ae_dscale hi hw

omit [Hyp.RealAPI] in
lemma valid_upper {X} (hx : X ∈ upper) : valid X := valid_of_nonneg (le_of_lt hx)

lemma bij_disk : BijOn dembed upper (cell inner (· 0) dscale) where
  left X hx := by
    have h := valid_upper hx
    refine ⟨dscale_dembed h ▸ factor_pos X, ?_, ?_⟩
    · beta_reduce; rw [dembed_time]
      have s := abs_lt.mp (stamp_mem X)
      exact ⟨s.1,s.2.le⟩
    · change 0 < defZ _
      rw [defZ_dembed h]; exact mul_pos (factor_pos _) hx
  right := ⟨fun _ hx _ hy eq => by
    rw [← dcoord_dembed (valid_upper hx), ← dcoord_dembed (valid_upper hy), eq],
   fun x hx => ⟨dcoord x, by
     change 0 < dcoord x 3
     exact pos_of_mul_pos_right (by rw [dcoord_last hx.1.ne']; exact hx.2.2) hx.1.le,
     dembed_dcoord hx.1 (abs_le.mpr ⟨hx.2.1.1.le, hx.2.1.2⟩)⟩⟩

omit [Hyp.RealAPI] in
lemma density_pos (X) : 0 < density X :=
  div_pos (pow_pos (factor_pos X) _) (pow_pos (sph.factor_pos _) _)

variable [Hyp.API]

lemma change_disk :
    Change volume upper dembed density (volume.restrict (cell inner (· 0) dscale)) := by
  have hd X (hx : X ∈ upper) := contDiffAt_dembed (valid_upper hx)
  rw [← bij_disk.image_eq]
  refine isVol_flat.change isVol_flat (measurableSet_lt measurable_const (measurable_pi_apply _))
    (fun X hx => (((cmAt_flat_iff.mpr (hd X hx)).cdAt (flat 4)).hasJacAt
      (by decide)).hasJacWithinAt) bij_disk.injOn ?_ ?_
  · intro X hx
    apply ContinuousAt.continuousWithinAt
    exact (contDiff_factor.continuous.continuousAt.pow _).div
      (((sph.contDiff_factor ∞).continuous.continuousAt.comp
        ((contDiff_sp (m := ∞)).continuous.continuousAt.comp (hd X hx).continuousAt)).pow _)
      (pow_ne_zero _ (sph.factor_pos _).ne')
  · intro X hx
    rw [← jacmat_eq_jac, det_dembed (valid_upper hx), abs_of_pos (density_pos _)]

lemma integral_disk {f : V 4 → E} (hi : IntegrableOn f slab)
    (hw : ∀ x, 0 < defZ x → f (wind x) = f x) :
    IntegrableOn (fun X => density X • f (dembed X)) upper ∧
    (∫ x in slab, f x) = (2 : ℝ) • ∫ X in upper, density X • f (dembed X) := by
  obtain ⟨h,k⟩ := twice_disk hi hw
  exact ⟨(change_disk.integrable f).mp h, k.trans (congrArg _ (change_disk.integral f))⟩

end

/-! ## Wall volume

The density in this case uses the round metric on the sphere.
The collar frame at the wall is orthonormal in the Euclidean
sense, so wall volume in the preferred components is the absolute
determinant of `wallCo`.
-/

def whole : Measure cyl := volume.prod area2

lemma mp_wall : MeasurePreserving wallWind whole whole :=
  (measurePreserving_add_right volume π).prod
    (sph.mp_orthogonal (-LinearMap.id) rad_neg (fun _ => rfl))

lemma ae_wall : ∀ᵐ p ∂whole, wallScale p ≠ 0 := by
  have he (p : cyl) : wallScale p = Real.cos p.1 - p.2.1 2 := by
    rw [wallScale, dscale, sph_wall, one_mul]; rfl
  simp only [he]
  exact ae_cos_prod area2 ((measurable_pi_apply 2).comp measurable_subtype_coe)

lemma restrict_whole : wallVol = whole.restrict (window univ Prod.fst) := by
  rw [show (window univ Prod.fst : Set cyl) = Ioc 0 (2*π) ×ˢ univ from rfl]
  rw [whole, ← Measure.prod_restrict, Measure.restrict_univ]; rfl

section
variable [Collar.Theory]

lemma co_bil (p : cyl) (v u : V 3) :
    bil ((wallCo p)ᵀ * wallCo p) v u =
      v 0 * u 0 + bil (sph.round p.2) (sp v) (sp u) := by
  have he : ∀ z z', z ⬝ᵥ z' = (F p *ᵥ z) ⬝ᵥ (F p *ᵥ z') := by
    intro z z'
    rw [← vecMul_transpose _ z, ← dotProduct_mulVec, mulVec_mulVec, F_orth, one_mulVec]
  have tx_dot (a b : ℝ) (x y : V 3) :
      tx a x ⬝ᵥ tx b y = a * b + x ⬝ᵥ y := Collar.dot_put _ _ _ _
  have cut (x y : V 3) : x ⬝ᵥ y = tx 0 x ⬝ᵥ tx 0 y := by rw [tx_dot, mul_zero, zero_add]
  rw [bil, ← mulVec_mulVec, dotProduct_mulVec, vecMul_transpose, cut,
    he, F, wallCo_mul, wallCo_mul, jac_cylMap, jac_cylMap, tx_dot, ← sph.dot_round]
  rfl

lemma dens_wallCo (p : cyl) : sph.dens p.2 = |(wallCo p).det| := by
  let M := (wallCo p)ᵀ * wallCo p
  have hh : M 0 0 = 1 := by
    rw [← bil_single M, co_bil, sp_single_zero, bil_zero_left, Pi.single_eq_same,
      mul_one, add_zero]
  have h (i : Fin 2) : M i.succ 0 = 0 := by
    rw [← bil_single M, co_bil, sp_single_zero, bil_zero_right,
      Pi.single_eq_of_ne (Ne.symm i.succ_ne_zero), zero_mul, add_zero]
  have e : M.submatrix Fin.succ Fin.succ = sph.round p.2 := by
    ext i j
    rw [submatrix_apply, ← bil_single M, co_bil, sp_single_succ, sp_single_succ,
      Pi.single_eq_of_ne (Ne.symm i.succ_ne_zero), zero_mul, zero_add, bil_single]
  have de : M.det = (sph.round p.2).det := by
    rw [det_succ_column_zero, Fin.sum_univ_succ, hh, Fin.succAbove_zero, e]
    simp [h]
  rw [sph.dens, ← de, show M = _ from rfl, det_mul, det_transpose, ← sq,
    Real.sqrt_sq_eq_abs]

variable [Hyp.API] [Hyp.RealAPI]

abbrev wcell : Set cyl := cell univ Prod.fst wallScale

omit [Collar.Theory] [Hyp.API] in
lemma bij_wall : BijOn wallEmbed univ wcell where
  left Y _ := by
    have h := abs_lt.mp (stamp_mem (packQ Y 0))
    rw [← dembed_time] at h
    exact ⟨by rw [wallScale_wallEmbed]; exact factor_pos _, ⟨h.1,h.2.le⟩, trivial⟩
  right :=
    ⟨(Function.LeftInverse.injective wallMap_wallEmbed).injOn, fun p hp =>
      ⟨wallMap p, trivial, wallEmbed_wallMap hp.1 (abs_le.mpr
        ⟨hp.2.1.1.le,hp.2.1.2⟩)⟩⟩

lemma jac_density (Y) :
    sph.dens (wallEmbed Y).2 * |(jac (flat 3) cyl wallEmbed Y).det| =
      factor (packQ Y 0)^3 := by
  have hp := (bij_wall.left (show Y ∈ univ from trivial)).1
  have c := ((cmAt_wallMap hp.ne').cdAt (flat 3)).of_le (show 1 ≤ (∞ : ℕ∞ω) by decide)
  have h := jac_comp Y c ((cd_wallEmbed.of_le (by decide)).cdAt)
  rw [show wallMap ∘ wallEmbed = id from funext wallMap_wallEmbed,
    jac_id, jac_wallMap hp.ne'] at h
  have k := congrArg Matrix.det h
  rw [det_one, det_mul, det_smul, det_mul, det_wallLor hp.ne', mul_assoc,
    Fintype.card_fin, inv_pow, eq_inv_mul_iff_mul_eq₀ (pow_ne_zero 3 hp.ne'),
    mul_one] at k
  have u := congrArg abs k
  rw [abs_of_pos (pow_pos hp 3), abs_mul, abs_mul, abs_neg, abs_one, one_mul] at u
  rw [dens_wallCo, ← u, wallScale_wallEmbed]

lemma change_wall :
    Change volume univ wallEmbed (fun Y => factor (packQ Y 0)^3)
      (whole.restrict wcell) := by
  have e : Continuous (fun Y : V 3 => packQ Y 0) := by
    rw [continuous_pi_iff]; intro i; fin_cases i <;> simp [packQ] <;> fun_prop
  rw [← bij_wall.image_eq]
  refine isVol_flat.change (isVol_line.prod (sph.isVol (n := 2))) .univ
    (fun X _ => ((cd_wallEmbed X).hasJacAt (by decide)).hasJacWithinAt)
    bij_wall.injOn ?_ ?_
  · exact ((contDiff_factor.continuous.comp e).pow 3).continuousOn
  intro X _
  rw [one_mul, one_mul]
  exact jac_density X

lemma integral_wall {f : cyl → E} (hi : Integrable f wallVol) (hw : ∀ p, f (wallWind p) = f p) :
    Integrable (fun Y => factor (packQ Y 0)^3 • f (wallEmbed Y)) ∧
    (∫ p, f p ∂wallVol) = (2 : ℝ) • ∫ Y, factor (packQ Y 0)^3 • f (wallEmbed Y) := by
  rw [restrict_whole] at hi ⊢
  obtain ⟨h,k⟩ := twice mp_wall .univ measurable_fst cm_wallScale.continuous.measurable
    (fun _ => .rfl) (fun _ => rfl) wallScale_wind ae_wall hi (fun p _ => hw p)
  rw [← integrableOn_univ, ← setIntegral_univ (μ := volume)]
  exact ⟨(change_wall.integrable f).mp h, k.trans (congrArg _ (change_wall.integral f))⟩

end
end Proof
end

theorem makeAPI [Hyp.RealAPI] [Hyp.API] [Collar.Theory] : API where
  factor_pos := Proof.factor_pos
  stamp_mem := Proof.stamp_mem
  embed_val := Proof.embed_val
  sin_stamp := Proof.sin_stamp
  cos_stamp := Proof.cos_stamp
  z_embed := Proof.z_embed
  scale_embed := Proof.scale_embed
  coord_embed := Proof.coord_embed
  embed_coord := Proof.embed_coord
  principal := Proof.principal
  factor_coord := Proof.factor_coord
  quad_coord := Proof.quad_coord
  dense := Proof.dense
  scale_antipode := Proof.scale_antipode
  coord_antipode := Proof.coord_antipode
  lor_antipode := Proof.lor_antipode
  scale_mirror := Proof.scale_mirror
  coord_mirror := Proof.coord_mirror
  contDiff_factor := Proof.contDiff_factor
  cd_embed := Proof.cd_embed
  cm_scale := Proof.cm_scale
  cm_numer := Proof.cm_numer
  cm_gradScale := Proof.cm_gradScale
  cm_jacNum := Proof.cm_jacNum
  cmAt_coord := Proof.cmAt_coord
  cmAt_lor := Proof.cmAt_lor
  E_scale := Proof.E_scale
  E_numer := Proof.E_numer
  jac_coord := Proof.jac_coord
  E_coord := Proof.E_coord
  jac_embed := Proof.jac_embed
  lor_orth := Proof.lor_orth
  lor_lorInv := Proof.lor_lorInv
  lorInv_lor := Proof.lorInv_lor
  det_lor := Proof.det_lor
  time_lor := Proof.time_lor
  factor_le := Proof.factor_le
  inv_factor_le := Proof.inv_factor_le
  lor_bound := Proof.lor_bound
  scale_stereo := Proof.scale_stereo
  numer_stereo := Proof.numer_stereo
  coord_stereo := Proof.coord_stereo
  valid_of_nonneg := Proof.valid_of_nonneg
  isOpen_valid := Proof.isOpen_valid
  valid_dcoord := Proof.valid_dcoord
  dembed_time := Proof.dembed_time
  stereo_dembed := Proof.stereo_dembed
  dcoord_dembed := Proof.dcoord_dembed
  dembed_dcoord := Proof.dembed_dcoord
  dprincipal := Proof.dprincipal
  dscale_dembed := Proof.dscale_dembed
  defZ_dembed := Proof.defZ_dembed
  dcoord_last := Proof.dcoord_last
  factor_dcoord := Proof.factor_dcoord
  ddense := Proof.ddense
  contDiff_dscale := Proof.contDiff_dscale
  contDiff_dnumer := Proof.contDiff_dnumer
  contDiffAt_dcoord := Proof.contDiffAt_dcoord
  contDiffAt_dlor := Proof.contDiffAt_dlor
  contDiffAt_dembed := Proof.contDiffAt_dembed
  smooth_lor_num := Proof.smooth_lor_num
  jac_dcoord := Proof.jac_dcoord
  dlor_orth := Proof.dlor_orth
  det_dlor := Proof.det_dlor
  det_dcoord := Proof.det_dcoord
  jac_dembed := Proof.jac_dembed
  det_dembed := Proof.det_dembed
  wind_wind := Proof.wind_wind
  contDiff_wind := Proof.contDiff_wind
  jac_wind := Proof.jac_wind
  defZ_wind := Proof.defZ_wind
  dscale_wind := Proof.dscale_wind
  dcoord_wind := Proof.dcoord_wind
  dlor_wind := Proof.dlor_wind
  dscale_pt_neg := Proof.dscale_pt_neg
  dcoord_pt_neg := Proof.dcoord_pt_neg
  collarLor_neg := Proof.collarLor_neg
  dcoord_cylMap := Proof.dcoord_cylMap
  dembed_wall := Proof.dembed_wall
  factor_wallMap := Proof.factor_wallMap
  wallScale_wallEmbed := Proof.wallScale_wallEmbed
  wallMap_wallEmbed := Proof.wallMap_wallEmbed
  wallEmbed_wallMap := Proof.wallEmbed_wallMap
  wallScale_wind := Proof.wallScale_wind
  wallMap_wind := Proof.wallMap_wind
  wallLor_wind := Proof.wallLor_wind
  wallDense := Proof.wallDense
  cm_wallScale := Proof.cm_wallScale
  cmAt_wallMap := Proof.cmAt_wallMap
  cmAt_wallLor := Proof.cmAt_wallLor
  cd_wallEmbed := Proof.cd_wallEmbed
  collarLor_wall := Proof.collarLor_wall
  wallLor_orth := Proof.wallLor_orth
  det_wallLor := Proof.det_wallLor
  wallLor_bound := Proof.wallLor_bound
  wallCo_mul := Proof.wallCo_mul
  det_wallCo_ne := Proof.det_wallCo_ne
  jac_wallMap := Proof.jac_wallMap
  integral_disk := Proof.integral_disk
  integral_wall := Proof.integral_wall

scoped[OAI.MathematicalPhysics.VacuumCollapse.SmoothBranching.Assembly.Main] attribute [instance] SmoothBranching.ADS.Dia.makeAPI

end
end

end OAI.MathematicalPhysics.VacuumCollapse.SmoothBranching.ADS.Dia
