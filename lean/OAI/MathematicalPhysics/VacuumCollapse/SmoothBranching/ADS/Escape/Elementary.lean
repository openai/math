module

public import OAI.MathematicalPhysics.VacuumCollapse.SmoothBranching.ADS.Escape.APICabin
public import OAI.MathematicalPhysics.VacuumCollapse.SmoothBranching.ADS.Leak.Rays.CapsRaysGeometry
public import OAI.MathematicalPhysics.VacuumCollapse.SmoothBranching.ADS.Years.PastRootTiming
public import OAI.MathematicalPhysics.VacuumCollapse.SmoothBranching.ADS.Escape.APIBounds
public import OAI.MathematicalPhysics.VacuumCollapse.SmoothBranching.ADS.CommonRMicroCapsLocalPW
import OAI.MathematicalPhysics.VacuumCollapse.SmoothBranching.ADS.Price
import OAI.MathematicalPhysics.VacuumCollapse.SmoothBranching.UltraChord
import OAI.MathematicalPhysics.VacuumCollapse.SmoothBranching.ReflectCommonEmptyFrameESU

/-!
# Elementary estimates

Cabin geometry, and consequences of the classical bootstrap.
-/

namespace OAI.MathematicalPhysics.VacuumCollapse.SmoothBranching.ADS.Escape

set_option autoImplicit false
noncomputable section
open scoped Ultra.Auction

/-!
## Cabin geometry

In the core case our spacetime patch is small, allowing a convenient affine
renormalization of stereographic coordinates: `plot` is aligned with the
frame at the center; up to scaling its Jacobian is nearly identity, and
chord lengths are nearly preserved on unit coordinate balls.

For the latter estimate we expand displacements using the mean derivative
across a segment, treating this derivative itself as a smooth family.
-/

section
open SmoothBranching.Extensions
open scoped Extensions.Matrix

open RM Ultra Years
open scoped _root_.ContDiff Matrix Matrix.Norms.Elementwise
open scoped FastInstances FastInstances.Elementwise
sb_fix_matrix

namespace Cabin

private lemma block_apply (a : ℝ) (M : Mat 3 3) (y : V 4) :
    (Patch.block a M)ᵀ *ᵥ y = vecT (a * y 0) (Mᵀ *ᵥ space y) := by
  funext i
  rw [Matrix.mulVec, dotProduct, Fin.sum_univ_succ]
  cases i using Fin.cases <;>
    simp [Patch.block, vecT_succ, Matrix.mulVec, dotProduct, space]

private lemma norm_space (y : V 4) : ‖space y‖ ≤ ‖y‖ :=
  (pi_norm_le_iff_of_nonneg (norm_nonneg _)).mpr fun _ => norm_le_pi_norm y _

private lemma norm_vecT {t M : ℝ} {x : V 3} (ht : |t| ≤ M) (hx : ‖x‖ ≤ M) :
    ‖vecT t x‖ ≤ M :=
  (pi_norm_le_iff_of_nonneg ((abs_nonneg _).trans ht)).mpr fun i =>
    Fin.cases ht (fun j => by rw [vecT_succ]; exact (norm_le_pi_norm x j).trans hx) i

variable (C : Cabin)

private lemma space_coord (y : V 4) :
    space (C.coord y) =
      space C.seat + C.R • ((C.s.sp.freq (space C.seat))ᵀ *ᵥ space y) := by
  rw [coord, Patch.freq, block_apply]
  funext i
  simp only [space, Pi.add_apply, Pi.smul_apply, vecT_succ]

private lemma scatter_eq (x : V 3) :
    C.scatter x = C.s.sp.pt (space C.seat + C.R • ((C.s.sp.freq (space C.seat))ᵀ *ᵥ x)) := by
  unfold scatter plot
  simp only [Patch.pt, space_coord, space_vecT]

private lemma plot_eq (y : V 4) :
    C.plot y = (C.c.1 + C.R * y 0, C.scatter (space y)) := by
  rw [scatter_eq, plot, Patch.pt, space_coord]
  refine Prod.ext ?_ rfl
  dsimp only
  rw [coord, Patch.freq, block_apply]
  change C.s.t + 8 * ((C.c.1 - C.s.t)/8 + C.R * (8⁻¹ * y 0)) = _
  ring

private lemma cd_coord : ContDiff ℝ ∞ C.coord :=
  contDiff_const.add (C.R • matCL 4 4 (C.s.freq C.seat)ᵀ).contDiff

private lemma jac_coord (y : V 4) :
    jac (flat 4) (flat 4) C.coord y = C.R • (C.s.freq C.seat)ᵀ := by
  let L := matCL 4 4 (C.s.freq C.seat)ᵀ
  have h : HasFDerivAt C.coord (C.R • L) y := (C.R • L).hasFDerivAt.const_add _
  rw [jac_flat, h.fderiv, map_smul]
  simp only [L, ContinuousLinearEquiv.symm_apply_apply]

variable [LocalGeoAPI]

private lemma plot_zero (hc : C.s.valid C.c) : C.plot 0 = C.c := by
  rw [plot, coord, Matrix.mulVec_zero, smul_zero, add_zero]
  exact C.s.pt_loc hc

private lemma cd_plot : Cd (flat 4) ESU ∞ C.plot :=
  C.s.cd_pt.comp (cd_flat_iff.mpr C.cd_coord)

private lemma smooth : ContDiff ℝ ∞ C.J :=
  (C.s.contDiff_cot.comp C.cd_coord).matrix_transpose.matrix_mul contDiff_const

private lemma jac_plot (y : V 4) :
    ESU.coframe (C.plot y) * jac (flat 4) ESU C.plot y = C.R • C.J y := by
  have h : (1 : ℕ∞ω) ≤ ∞ := WithTop.coe_le_coe.mpr le_top
  change ESU.coframe (C.s.pt (C.coord y)) * jac (flat 4) ESU (C.s.pt ∘ C.coord) y = _
  rw [jac_comp (M := flat 4) (N := flat 4) (f := C.coord) y (C.s.cd_pt.of_le h _)
    ((cd_flat_iff.mpr C.cd_coord).of_le h y),
    ← Matrix.mul_assoc, C.s.jac_pt, jac_coord, Matrix.mul_smul]
  rfl

private lemma det (y : V 4) : (C.J y).det ≠ 0 := by
  have h (x : V 4) : (C.s.freq x).det * (C.s.cot x).det ≠ 0 := by
    rw [← Matrix.det_mul, C.s.freq_cot, Matrix.det_one]; exact one_ne_zero
  rw [J, Matrix.det_mul, Matrix.det_transpose, Matrix.det_transpose]
  exact mul_ne_zero (right_ne_zero_of_mul (h _)) (left_ne_zero_of_mul (h _))

end Cabin

/-- Smooth families on unit balls with a small parameter. -/
private lemma parametric
    {X Y Z : Type} [NormedAddCommGroup X] [NormedSpace ℝ X] [ProperSpace X]
    [NormedAddCommGroup Y] [NormedSpace ℝ Y] [ProperSpace Y]
    [NormedAddCommGroup Z] [NormedSpace ℝ Z] [CompleteSpace Z]
    {F : SPatch → ℝ × X × Y → Z} (h : ∀ s, ContDiff ℝ ∞ (F s))
    (s : Hy SPatch)
    {R : Hy ℝ} (hR : Ev (‖R‖ ≤ 1))
    {x : Hy X} (hx : Ev (‖x‖ ≤ 1))
    {y : Hy Y} (hy : Ev (‖y‖ ≤ 1)) :
    AllJetAt .base R (fun z => F s (R,x,z) - F s (0,x,z)) y := by
  have hy' : AllJetAt .base 1 (fun z => (x,z)) y :=
    (AllJetAt.const (by aprice [hx])).prodMk (.id (by aprice [hy]))
  have hf : AllJetAt .base 1 (fun z => (R,x,z)) y :=
    (AllJetAt.const (by aprice [hR])).prodMk hy'
  have hg : AllJetAt .base 1 (fun z => ((0 : ℝ),x,z)) y :=
    AllJetAt.zero.prodMk hy'
  have hd : AllJetAt .base R (fun z => (R,x,z) - (0,x,z)) y := by
    simp only [Prod.mk_sub_mk, sub_zero, sub_self]
    exact (AllJetAt.const (by aprice [])).prodMk (AllJetAt.zero.prodMk .zero)
  refine (hd.comp_sub (B := 1) (h := F s) hf hg ?_).mono (by aprice [])

  intro z hz
  obtain ⟨t, ht⟩ : ∃ t : SPatch, Ev (s = t) := by
    have H : Ev (s = ⟨false⟩ ∨ s = ⟨true⟩) := .of_forall (by
      intro i
      rcases s with ⟨_ | _⟩
      · exact .inl rfl
      · exact .inr rfl)
    exact (ev_or.mp H).elim (fun h => ⟨_, h⟩) (fun h => ⟨_, h⟩)
  have hb : Ev (z ∈ Metric.closedBall 0 1) := by
    filter_upwards [hR, hx, hy, hz] with i r u v seg
    exact (convex_closedBall ..).segment_subset
      (mem_closedBall_zero_iff.mpr (max_le r (max_le u v)))
      (mem_closedBall_zero_iff.mpr (max_le (by simp) (max_le u v))) seg
  exact (AllJetAt.of_compact (isCompact_closedBall ..)
    (fun _ _ => (h t).contDiffAt) hb).congr
    (by filter_upwards [ht] with i e; rw [e])

namespace Cabin

variable [LocalGeoAPI]

private def cFamily (s : SPatch) (p : ℝ × V 4 × V 4) : V 4 :=
  p.2.1 + p.1 • (((Patch.mk s 0).freq p.2.1)ᵀ *ᵥ p.2.2)

private lemma cd_cFamily (s : SPatch) : ContDiff ℝ ∞ (cFamily s) :=
  contDiff_snd.fst.add (contDiff_fst.smul
    ((((Patch.mk s 0).contDiff_freq.comp contDiff_snd.fst).matrix_transpose).matrix_mulVec
     contDiff_snd.snd))

private def jFamily (s : SPatch) (p : ℝ × V 4 × V 4) : Mat 4 4 :=
  ((Patch.mk s 0).cot (cFamily s p))ᵀ * ((Patch.mk s 0).freq p.2.1)ᵀ

private lemma cd_jFamily (s : SPatch) : ContDiff ℝ ∞ (jFamily s) :=
  (((Patch.mk s 0).contDiff_cot.comp (cd_cFamily s)).matrix_transpose).matrix_mul
    (((Patch.mk s 0).contDiff_freq.comp contDiff_snd.fst).matrix_transpose)

private lemma jFamily_zero (s : SPatch) (x y : V 4) :
    jFamily s (0,x,y) = 1 := by
  simp only [jFamily, cFamily, zero_smul, add_zero, ← Matrix.transpose_mul,
    Patch.freq_cot, Matrix.transpose_one]

private def liftPt (s : SPatch) (x : V 3) : V 4 := (s.pt x).1

private lemma cd_liftPt (s : SPatch) : ContDiff ℝ ∞ (liftPt s) :=
  cd_flat_iff.mp ((sph.cd_incl _).comp s.cd_pt)

private def axis (s : SPatch) (x : V 3) : V 3 →L[ℝ] V 3 :=
  matCL 3 3 (s.freq x)ᵀ

private lemma cd_axis (s : SPatch) : ContDiff ℝ ∞ (axis s) :=
  (matCL 3 3).contDiff.comp s.contDiff_freq.matrix_transpose

private def reach (s : SPatch) (p : ℝ × V 3 × V 3 × V 3) : V 3 →L[ℝ] V 4 :=
  (chord (liftPt s) (p.2.1 + p.1 • axis s p.2.1 p.2.2.1,
                      p.2.1 + p.1 • axis s p.2.1 p.2.2.2)).comp (axis s p.2.1)

private lemma cd_reach (s : SPatch) : ContDiff ℝ ∞ (reach s) := by
  have h : ContDiff ℝ ∞ (chord (liftPt s)) := contDiff_iff_contDiffAt.mpr fun _ =>
    contDiffAt_chord (fun _ _ => by simpa using (cd_liftPt s).contDiffAt) (by simp)
  have a : ContDiff ℝ ∞ (fun p : ℝ × V 3 × V 3 × V 3 => axis s p.2.1) :=
    (cd_axis s).comp contDiff_snd.fst
  exact (h.comp
    ((contDiff_snd.fst.add (contDiff_fst.smul (a.clm_apply contDiff_snd.snd.fst))).prodMk
      (contDiff_snd.fst.add (contDiff_fst.smul (a.clm_apply contDiff_snd.snd.snd))))).clm_comp a

private lemma lift_diff (s : SPatch) (r : ℝ) (x y z : V 3) :
    liftPt s (x + r • axis s x y) - liftPt s (x + r • axis s x z) =
      r • reach s (r,x,y,z) (y-z) := by
  rw [← chord_apply_sub (fun _ _ => ((cd_liftPt s).of_le
        (WithTop.coe_le_coe.mpr le_top)).contDiffAt),
      add_sub_add_left_eq_sub, ← smul_sub, map_smul, ← map_sub]
  rfl

private lemma rad_reach_zero (s : SPatch) (x y z v : V 3) :
    rad (reach s (0,x,y,z) v) = rad v := by
  have hpt := s.cd_pt.of_le (show (1 : ℕ∞ω) ≤ ∞ from WithTop.coe_le_coe.mpr le_top) x
  have he : jac (flat 3) S3 s.pt x *ᵥ axis s x v = S3.frame (s.pt x) *ᵥ v := by
    rw [← S3.frame_coframe (s.pt x) (jac (flat 3) S3 s.pt x *ᵥ axis s x v)]
    have e : S3.coframe (s.pt x) *ᵥ jac (flat 3) S3 s.pt x *ᵥ axis s x v = v := by
      rw [Matrix.mulVec_mulVec, s.jac_pt, axis, matCL_apply,
          Matrix.mulVec_mulVec, ← Matrix.transpose_mul, s.freq_cot, Matrix.transpose_one,
          Matrix.one_mulVec]
    rw [e]
  have h := sph.frame_jac hpt (axis s x v)
  rw [he, S3.sph_frame_mulVec, mderiv_flat] at h
  change _ = fderiv ℝ (liftPt s) x (axis s x v) at h
  simp only [reach, zero_smul, add_zero, chord_diag, ContinuousLinearMap.comp_apply, ← h,
    rad, S3.basis_dot]

omit [LocalGeoAPI] in
private lemma rad_four (u : V 4) : rad u ≤ 2 * ‖u‖ := by
  have h := rad_le u
  norm_num at h
  exact h.trans (mul_le_mul_of_nonneg_right (Real.sqrt_le_iff.mpr (by norm_num)) (norm_nonneg _))

private lemma rad_reach_le (s : SPatch) (x y z v : V 3) (r : ℝ)
    (h : 2 * ‖reach s (r,x,y,z) - reach s (0,x,y,z)‖ ≤ √r) :
    rad (reach s (r,x,y,z) v) ≤ (1 + √r) * rad v := by
  let L := reach s (r,x,y,z)
  let J := reach s (0,x,y,z)
  calc
    _ ≤ rad (J v) + rad ((L-J) v) :=
      (congrArg rad (show L v = J v + (L-J) v from (add_sub_cancel _ _).symm)).trans_le
        (rad_add_le ..)
    _ ≤ rad v + 2 * (‖L-J‖ * rad v) :=
      add_le_add (rad_reach_zero s x y z v).le ((rad_four _).trans
        (mul_le_mul_of_nonneg_left (((L-J).le_opNorm v).trans
          (mul_le_mul_of_nonneg_left (norm_le_rad _) (norm_nonneg _))) zero_le_two))
    _ ≤ _ := by
      rw [← mul_assoc, add_mul (1 : ℝ), one_mul]
      exact add_le_add le_rfl (mul_le_mul_of_nonneg_right h (rad_nonneg _))

private def ChordOK (C : Cabin) : Prop :=
  ∀ x y : V 3, ‖x‖ ≤ 1 → ‖y‖ ≤ 1 →
    rad ((C.scatter x).1 - (C.scatter y).1) ≤ C.R * (1 + √(C.R)) * rad (x - y)

private lemma plot_dist (C : Cabin) (hc : C.s.valid C.c) (hr : 0 < C.R) (hs : √(C.R) ≤ 0.01)
    (h : C.ChordOK) (y : V 4) (hy : ‖y‖ ≤ 1) : dist (C.plot y) C.c ≤ 1.8 * C.R * ‖y‖ := by
  rw [← C.plot_zero hc, plot_eq C y, plot_eq C 0, Prod.dist_eq]
  refine max_le ?_ ?_
  · change dist (C.c.1 + C.R * y 0) (C.c.1 + C.R * 0) ≤ _
    rw [Real.dist_eq, mul_zero, add_zero, add_sub_cancel_left, abs_mul, abs_of_pos hr]
    exact mul_le_mul (by linarith only [hr]) (norm_le_pi_norm y 0) (abs_nonneg _) (by positivity)
  · change dist (C.scatter (space y)).1 (C.scatter 0).1 ≤ _
    rw [dist_eq_norm]
    refine le_trans ((norm_le_rad _).trans (h _ 0 ((norm_space y).trans hy) (by simp))) ?_
    rw [sub_zero]
    have sq : √(3:ℝ) ≤ 1.74 := Real.sqrt_le_iff.mpr (by norm_num)
    have r := rad_le (space y)
    norm_num at r
    calc
      _ ≤ (C.R * 1.01) * (1.74 * ‖y‖) :=
        mul_le_mul (mul_le_mul_of_nonneg_left (by linarith only [hs]) hr.le)
          (r.trans (mul_le_mul sq (norm_space y) (norm_nonneg _) (by norm_num)))
          (rad_nonneg _) (by positivity)
      _ ≤ _ := by rw [← mul_assoc]; exact mul_le_mul_of_nonneg_right (by linarith only [hr]) (norm_nonneg _)

private lemma plot_preimage (C : Cabin) (hr : 0 < C.R) (p : ESU) (hp : p ∈ C.spot)
    (hv : C.s.sp.valid p.2)
    (h : ‖(C.s.sp.cot (space C.seat))ᵀ *ᵥ (C.s.sp.loc p.2 - space C.seat)‖ ≤ 0.000004 * C.R) :
    ∃ y : V 4, ‖y‖ ≤ 0.000004 ∧ C.plot y = p := by
  change dist p C.c ≤ _ at hp
  rw [Prod.dist_eq, Real.dist_eq] at hp
  refine ⟨vecT ((p.1-C.c.1)/C.R)
    (C.R⁻¹ • ((C.s.sp.cot (space C.seat))ᵀ *ᵥ (C.s.sp.loc p.2 - space C.seat))),
    norm_vecT ?_ ?_, ?_⟩
  · rw [abs_div, abs_of_pos hr, div_le_iff₀ hr]
    exact (le_max_left ..).trans (hp.trans (mul_le_mul_of_nonneg_right (by norm_num) hr.le))
  · rw [norm_smul, norm_inv, Real.norm_of_nonneg hr.le, inv_mul_le_iff₀ hr, mul_comm]
    exact h
  · rw [plot_eq, scatter_eq, space_vecT, vecT_zero, Matrix.mulVec_smul, Matrix.mulVec_mulVec,
        ← Matrix.transpose_mul, C.s.sp.cot_freq, Matrix.transpose_one, Matrix.one_mulVec,
        smul_smul, mul_inv_cancel₀ hr.ne', one_smul, add_sub_cancel,
        C.s.sp.pt_loc hv, mul_div_cancel₀ _ hr.ne', add_sub_cancel]

omit [LocalGeoAPI] in
private lemma qlen (p c : S3) : dist (p*c⁻¹) 1 ≤ 2 * dist p c := by
  change dist (p*c⁻¹).1 (1:S3).1 ≤ 2 * dist p.1 c.1
  rw [dist_eq_norm, dist_eq_norm, ← mul_inv_cancel c]
  apply (norm_le_rad _).trans
  rw [S3.chord_right]
  exact rad_four _

omit [LocalGeoAPI] in
private lemma im_le (q : S3) : ‖imQ q.1‖ ≤ dist q 1 := by
  have h : imQ q.1 = imQ (q.1 - (1:S3).1) := by
    funext i
    change q.1 i.castSucc = q.1 i.castSucc - (1:S3).1 i.castSucc
    rw [show (1:S3).1 i.castSucc = 0 from by fin_cases i <;> rfl, sub_zero]
  rw [h]
  change _ ≤ dist q.1 (1:S3).1
  rw [dist_eq_norm]
  exact (pi_norm_le_iff_of_nonneg (norm_nonneg _)).mpr
    fun i => norm_le_pi_norm (q.1 - (1:S3).1) i.castSucc

private structure Thin (C : Hy Cabin) : Prop where
  tiny : C.R ≺ 1
  pos : Ev (0 < C.R)
  flat : Ev (‖C.seat‖ ≤ 0.1)
  chart : Ev (C.s.valid C.c)

variable {C : Hy Cabin} (H : Thin C)
include H

private lemma spot_cover :
    Ev (∀ p ∈ C.spot, ∃ y : V 4, ‖y‖ ≤ 0.000004 ∧ C.plot y = p) := by
  obtain ⟨K, hk, δ, hd, cover⟩ := SPatch.loc_mul
  have pay : Ev (C.R ≤ δ ∧ K * C.R ^ 2 ≤ 0.000001 * C.R) := by
    aprice [hd, H.tiny, H.pos]
  filter_upwards [H.pos, H.flat, H.chart, pay] with i hr hf hc pay
  intro p hp
  let q := p.2 * C.c.2⁻¹
  have dq : dist q 1 ≤ 0.000003 * C.R := by
    change dist p C.c ≤ _ at hp
    rw [Prod.dist_eq, max_le_iff] at hp
    exact (qlen ..).trans (by linarith only [hp.2])
  have dq' : dist q 1 ≤ C.R :=
    dq.trans (mul_le_of_le_one_left hr.le (by norm_num))
  have ht : C.s.sp.pt (space C.seat) = C.c.2 :=
    congrArg Prod.snd (C.s.pt_loc hc)

  have hz := cover C.s.sp (space C.seat) ((norm_space _).trans (hf.trans (by norm_num)))
    q (dq'.trans pay.1)
  rw [ht, show q * C.c.2 = p.2 from inv_mul_cancel_right ..] at hz
  refine plot_preimage C hr p hp hz.1 ?_
  have herr := hz.2.trans ((mul_le_mul_of_nonneg_left
    (pow_le_pow_left₀ dist_nonneg dq' 2) hk.le).trans pay.2)
  refine (norm_le_norm_sub_add _ (imQ q.1)).trans ?_
  exact (add_le_add herr ((im_le q).trans dq)).trans (by linarith only)

omit [LocalGeoAPI] in
private lemma Thin.nR : Ev (‖C.R‖ ≤ 1) := by aprice [H.tiny]

omit [LocalGeoAPI] in
private lemma Thin.nx : Ev (‖C.seat‖ ≤ 1) :=
  H.flat.mono fun h => h.trans (by norm_num)

private lemma jet_J (y : Hy (V 4)) (hy : Ev (‖y‖ ≤ 1)) :
    AllJetAt .base C.R (fun z => C.J z - 1) y := by
  have e := parametric cd_jFamily C.s.sp H.nR H.nx hy
  simp only [jFamily_zero] at e
  exact e

private lemma tiny_coord : Ev (∀ y : V 4, ‖y‖ ≤ 1 → ‖C.coord y‖ ≤ 1/8) := by
  refine ev_forall.mpr fun y => ev_imp.mpr fun hy => ?_
  have e : ‖C.coord y - C.seat‖ ≲[Budget.base] C.R := by
    simpa only [cFamily, zero_smul, add_zero] using!
      (parametric cd_cFamily C.s.sp H.nR H.nx hy).val
  have h : Ev (‖C.coord y‖ ≤ ‖C.coord y - C.seat‖ + ‖C.seat‖) :=
    .of_forall (norm_le_norm_sub_add _ _)
  aprice [e, H.tiny, H.flat, h]

private lemma chordOK : Ev C.ChordOK := by
  unfold ChordOK
  refine ev_forall.mpr fun y => ev_forall.mpr fun z => ev_imp.mpr fun hy => ev_imp.mpr fun hz => ?_
  let x : Hy (V 3) := space C.seat
  have hx : Ev (‖x‖ ≤ 1) := H.nx.mono fun h => (norm_space _).trans h
  have hyz : Ev (‖(y,z)‖ ≤ 1) := (hy.and hz).mono fun h => max_le h.1 h.2
  have e := (parametric cd_reach C.s.sp H.nR hx hyz).val
  have k : Ev (2 * ‖reach C.s.sp (C.R,x,y,z) - reach C.s.sp (0,x,y,z)‖ ≤ √(C.R)) := by
    aprice [H.pos, H.tiny, e]
  filter_upwards [H.pos, k] with i hr hk
  rw [scatter_eq, scatter_eq]
  change rad (liftPt C.s.sp (x + C.R • axis C.s.sp x y) -
    liftPt C.s.sp (x + C.R • axis C.s.sp x z)) ≤ _
  rw [lift_diff, rad_smul, abs_of_pos hr, mul_assoc C.R]
  exact mul_le_mul_of_nonneg_left (rad_reach_le _ _ _ _ _ _ hk) hr.le

end Cabin

namespace Cabin

private lemma pole [Leak.Rays.Stripe] (C : Cabin)
    (hr : C.R ≤ 0.001) (hw : Leak.width C.c ≤ 4 * C.R)
    (p : ESU) (hp : p ∈ Metric.closedBall C.c C.R) : 0.9 < |ESU.z p| := by
  obtain ⟨j, hj⟩ := Leak.Rays.Stripe.nearest C.c
  let a : ESU := (j*Real.pi, if 0 ≤ ESU.z C.c then 1 else -1)
  have dz : |ESU.z p - ESU.z a| ≤ C.R + 5 * Leak.width C.c := by
    refine le_trans ?_ ((dist_triangle p C.c a).trans (add_le_add hp hj))
    rw [Prod.dist_eq]
    refine le_trans ?_ (le_max_right ..)
    change _ ≤ dist p.2.1 a.2.1
    rw [dist_eq_norm]
    exact norm_le_pi_norm (p.2.1 - a.2.1) 3
  have h : |ESU.z a| = 1 := by
    dsimp only [a]
    split
    · exact abs_one
    · change |(-1:ℝ)| = 1
      rw [abs_neg, abs_one]
  have h' := (abs_abs_sub_abs_le_abs_sub (ESU.z p) (ESU.z a)).trans dz
  linarith only [hr, hw, h, (abs_le.mp h').1]

attribute [local price_def] Null.Bcore Core Λ N alpha gam

variable [Request] [Design] [Scene] [Sparse] [Pace] [Timing]

private lemma small [Span] [GoodSpan] {C : Hy Cabin} (_ : Valid C) (hc : Ev C.Core) :
    Ev (C.R ≤ m ^ (gam / 2)) := by
  have env := (Timing.envelope C.c.1).mono fun h => h.1
  price [hc, env]

private lemma thin [Span] [GoodSpan] {C : Hy Cabin} (h : Valid C) (hc : Ev C.Core) : Thin C := by
  have pos := h.shape.mono fun h => h.pos
  exact ⟨by price [small h hc, pos], pos, h.shape.mono fun h => h.seat, h.shape.mono fun h => h.chart⟩

public theorem cabinAPI [LocalGeoAPI] [Leak.Rays.Stripe] : CabinAPI where
  cd_plot C := cd_plot C
  jac_plot C := jac_plot C
  det C := det C
  smooth C := smooth C
  plot_eq C := plot_eq C
  plot_zero C := plot_zero C
  scatter_eq C := scatter_eq C
  small := small
  precise := by
    intro _ _ C h hc
    have H := thin h hc
    have pay : Ev (√(C.R) ≤ 0.01 ∧ C.R ≤ 0.001) := by
      have h' : Ev (C.R ≤ 0.01 ^ 2) := by aprice [H.tiny]
      exact h'.mono fun hh => ⟨Real.sqrt_le_iff.mpr ⟨by norm_num, hh⟩, hh.trans (by norm_num)⟩
    filter_upwards [h.shape, tiny_coord H, chordOK H, spot_cover H, pay] with i s tc ok spot pay
    exact ⟨tc, ok, plot_dist _ s.chart s.pos pay.1 ok, spot, pole _ pay.2 s.width⟩
  jet h hc y hy := jet_J (thin h hc) y hy

end Cabin
end

public section
scoped[OAI.MathematicalPhysics.VacuumCollapse.SmoothBranching.Assembly.Main] attribute [instance] SmoothBranching.ADS.Escape.Cabin.cabinAPI

/-!
## Consequences of the classical bootstrap

The main tools are the drift of the weights and ordinary Sobolev embedding
on unit time windows. We also estimate the weights explicitly on a terminal
interval.
-/

open Ultra Years
open scoped ContDiff
open scoped FastInstances FastInstances.Normed

variable [Request] [Design]

attribute [local price_def] L N alpha D b gam

private lemma D_room : Request.k + 112 ≤ D := by price []

lemma one_le_L [Moment] : 1 ≤ L :=
  Real.one_le_rpow_of_pos_of_le_one_of_nonpos d_pos d_lt_one.le (by norm_num)

lemma mem_box [Moment] [Horizon] (ht : 0 < tT) {u : ℝ} (hu : u ∈ history) :
    ∃ t ∈ times, u ∈ box t := by
  rcases hu with ⟨hl, hr⟩
  rcases le_total u (-L + 1) with h|h
  · exact ⟨-L + 1/2, ⟨le_rfl, by linarith only [ht, one_le_L]⟩, by linarith, by linarith⟩
  · exact ⟨u - 1/2, ⟨by linarith, by linarith⟩, by linarith, by linarith⟩

private lemma Regular.cts [Moment] [Horizon] {v : ESU → Action.State}
    (hv : Regular v) (w : List (Fin 4)) (_ : w.length ≤ D) :
    ContinuousOn (Ederivs w v) (iSlab history) :=
  fun p hp => ((hv p hp).Ederivs w).continuousAt.continuousWithinAt

variable [Scene] [Sparse]

private lemma cap_majorant :
    Ev (m ^ (0.046 : ℝ) *
      (N ^ b * m ^ (-gam) * Real.exp (gam/10*((1-gam)*(-Real.log m)))) ^ (D+101)
      ≤ m ^ (0.03 : ℝ)) := by
  price []

variable [Pace] [Timing]

private lemma cap_long : Ev (10 * L ≤ gam/10 * fullT) := by
  price [Timing.full]

variable [Span] [GoodSpan]

lemma cap_estimate : Ev (∀ t ∈ history, tT - t ≤ gam/10 * fullT →
    mu t * P t ^ (D+101) ≤ m ^ (0.03 : ℝ)) := by
  refine ev_forall.mpr fun t => ?_
  filter_upwards [cap_majorant, Timing.room, Timing.envelope t, Timing.rates] with i Mj R env rates
  intro ht hd
  have spos := (Real.rpow_pos_of_pos M_pos _).trans_le rates.1
  have he : sigma * tT - slow t ≤ gam/10*((1-gam)*(-Real.log m)) := by
    rw [R.slow_eq (history_subset ht), ← mul_sub]
    apply (mul_le_mul_of_nonneg_left hd spos.le).trans_eq
    rw [mul_left_comm, fullT, mul_div_cancel₀ _ spos.ne']
  refine le_trans ?_ Mj
  refine mul_le_mul env.2.2.2.1 (pow_le_pow_left₀ (P_pos _).le ?_ _)
    (pow_nonneg (P_pos _).le _) (Real.rpow_nonneg m_pos.le _)
  exact mul_le_mul_of_nonneg_left (Real.exp_le_exp.mpr he)
    (mul_nonneg (Real.rpow_nonneg N_pos.le _) (Real.rpow_nonneg m_pos.le _))

private lemma price_drift (C : ℝ) (hc : 0 ≤ C) :
    Ev (∀ t s : ℝ, s ∈ box t → C * priceD t ≤ mu s * P s ^ (D+101)) := by
  refine ev_forall.mpr fun t => ev_forall.mpr fun s => ev_imp.mpr fun hs => ?_
  have hd : Ev (|foldTime (t - s)| ≤ d ^ (-4 : ℝ)) := by
    filter_upwards [hs, Timing.room] with i h R
    have h1 : |t - s| ≤ 1/2 := abs_le.mpr (by rcases h with ⟨_, _⟩; constructor <;> linarith)
    rw [foldTime_eq (h1.trans_lt (by linarith only [R.1, R.2, one_le_L]))]
    exact (h1.trans (half_le_self zero_le_one)).trans
      (Real.one_le_rpow_of_pos_of_le_one_of_nonpos d_pos d_lt_one.le (by norm_num))
  have absorb : Ev (C * 2 * 2^(D+100) ≤ m ^ (-gam)) := by
    generalize C * 2 * 2^(D+100) = B
    price []
  filter_upwards [Timing.drift t s hd, Timing.envelope s, absorb] with i drift env pay
  calc
    _ ≤ C * ((2 * mu s) * (2 * P s) ^ (D+100)) :=
      mul_le_mul_of_nonneg_left
        (mul_le_mul drift.2.1 (pow_le_pow_left₀ (P_pos _).le drift.1 _)
          (pow_nonneg (P_pos _).le _) (mul_nonneg zero_le_two (mu_pos _).le)) hc
    _ = mu s * (P s ^ (D+100) * (C * 2 * 2^(D+100))) := by
      rw [mul_pow]; ac_rfl
    _ ≤ mu s * (P s ^ (D+100) * P s) :=
      mul_le_mul_of_nonneg_left (mul_le_mul_of_nonneg_left (pay.trans env.1)
        (pow_nonneg (P_pos _).le _)) (mu_pos _).le
    _ = _ := by rw [← pow_succ]

variable [RM.LocalPWAPI]

private lemma valid_aux : Ev (∀ {v}, Regular v → score v ≤ 1 → Paid v) := by
  obtain ⟨C, hc, estimates⟩ := RM.slabEstimates Action.State D 0
  have hc0 := zero_le_one.trans hc
  have hk := D_room
  have hg : gam ≤ 10 := by price []
  filter_upwards [price_drift C hc0, Timing.room, cap_long, cap_estimate] with i drift R long cap
  intro v hv hs
  have hb := (score_le_iff 1 R hv.cts).mp hs
  simp only [one_mul] at hb
  have jets (p) (hp : p ∈ iSlab history) (w : List (Fin 4)) (hw : w.length ≤ D - 8) :
      ‖Ederivs w v p‖ ≤ mu p.1 * P p.1 ^ (D + 101) := by
    obtain ⟨t, ht, h⟩ := mem_box R.1 hp.1
    have e := (estimates (by linarith only : t-1/2 + 1/4 ≤ t+1/2)).1
    refine le_trans ?_ (drift t _ h)
    refine le_trans ?_ (mul_le_mul_of_nonneg_left (hb.1 t ht) hc0)
    exact e.sup (fun x hx => (hv x ⟨box_sub ht hx.1, hx.2⟩).of_le
      (WithTop.coe_le_coe.mpr le_top)) (by omega) ⟨h, hp.2⟩
  refine ⟨hv, hs, hb.1, hb.2, jets, ?_, ?_⟩
  · exact fun p hp hl w hw => (jets p hp w hw).trans
      (cap _ hp.1 ((sub_le_comm.mp hl).trans long))
  · intro hf p hp w hw
    have hl : (1 - gam/10)*tT ≤ p.1 := hf.symm ▸ hp.1.1
    have h0 := mul_nonneg (show 0 ≤ 1 - gam/10 by linarith only [hg]) R.1.le
    have up : p.1 ∈ history :=
      ⟨(neg_nonpos.mpr L_pos.le).trans (h0.trans hl), hf.symm ▸ hp.1.2⟩
    exact (jets p ⟨up, hp.2⟩ w (by omega)).trans <|
      cap _ up (by rw [← hf]; linarith only [hl])

omit [Span] [GoodSpan] in
theorem bounds : Bounds where
  valid := by
    refine ev_forall.mpr fun hz => ev_imp.mpr fun h => ?_
    let : Span := ⟨hz⟩
    let : GoodSpan := ⟨h⟩
    exact valid_aux
  improve := by
    filter_upwards [Timing.room_all] with i room
    intro hz ht v hv hc hs
    exact (score_le_iff _ (room ht) hv.cts).mpr ⟨hc, hs⟩

scoped[OAI.MathematicalPhysics.VacuumCollapse.SmoothBranching.Assembly.Main] attribute [instance] SmoothBranching.ADS.Escape.bounds

end
end

end OAI.MathematicalPhysics.VacuumCollapse.SmoothBranching.ADS.Escape
