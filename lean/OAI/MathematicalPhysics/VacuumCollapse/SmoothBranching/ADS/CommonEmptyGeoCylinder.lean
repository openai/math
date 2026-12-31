module

public import OAI.MathematicalPhysics.VacuumCollapse.SmoothBranching.ADS.CommonEmptyGeoRealAPI
public import OAI.MathematicalPhysics.VacuumCollapse.SmoothBranching.ADS.CommonEmptyGeoZoomAPI
public import OAI.MathematicalPhysics.VacuumCollapse.SmoothBranching.ADS.CommonEmptyKmanAPI
public import OAI.MathematicalPhysics.VacuumCollapse.SmoothBranching.ADS.Collar.CommonEmptyGeoShiftAPI
public import OAI.MathematicalPhysics.VacuumCollapse.SmoothBranching.ADS.WAction.WaveWBaseActionTheory
import OAI.MathematicalPhysics.VacuumCollapse.SmoothBranching.ADS.Cal.Coeff
import OAI.MathematicalPhysics.VacuumCollapse.SmoothBranching.ReflectCommonEmptyFrameESU
import OAI.MathematicalPhysics.VacuumCollapse.SmoothBranching.ADS.Hyp.CommonEmptyGeoCone
import Mathlib.Tactic.ScopedNS

/-!
# Cylinder frames in disk coordinates

We identify the global quaternion frames in the disk chart.
A vector in these frames is that of an infinitesimal multiplication
on the left, corresponding to the right-invariant convention. On
spatial vectors the compact coframe is a scaled rotation `A`, the
Cayley transform of the skew matrix `x × ·`. This is related to
the frame conversion between left and right handed versions:
conjugation by the unit quaternion is `A²`. This makes it easy to
express inversion on the three-sphere as well (it negates disk spatial
position), with frame rotation `-A⁻²`. Composing it with the antipodal
map we get the mirror, transforming similarly.

Finally, the last part is on rotating these backgrounds: geometrically
it's a time screw diffeomorphism on the cylinder, but we compute in
disk coordinates. We work directly in the local calculus and can use
this over any of our fields, in particular for the detuning computations.
-/

namespace OAI.MathematicalPhysics.VacuumCollapse.SmoothBranching.ADS

set_option autoImplicit false
noncomputable section

section
namespace Hyp.Proof

open Collar Matrix

variable {F : Type} [Field F]

/-! ## Algebra of quaternion frames

Matrix `B` is right multiplication by q, restricted to the
imaginary components. -/

def quat (x : V4 F) : V4 F := packQ (spatial x) (z x)

def bar (p : V4 F) : V4 F := packQ (-imQ p) (reQ p)

def mul (p q : V4 F) : V4 F :=
  packQ (reQ p • imQ q + reQ q • imQ p + spin (imQ p) (imQ q))
        (reQ p * reQ q - imQ p ⬝ᵥ imQ q)

def B (x : V4 F) : M3 F := z x • 1 - crossMat (spatial x)

theorem B_eq (x : V4 F) : B x = (axes x)ᵀ - f x • nn (tail x) := by
  rw [B, spatial, C_smul, axes, transpose_add, transpose_smul, transpose_one,
    transpose_smul, transpose_add, C_transpose, nn, transpose_vecMulVec,
    smul_add, smul_neg, f]
  abel

theorem mul_basis (x : V4 F) (u : V3 F) :
    mul (packQ u 0) (quat x) = packQ (B x *ᵥ u) (-(spatial x ⬝ᵥ u)) := by
  rw [mul, quat, imQ_packQ, imQ_packQ, reQ_packQ, reQ_packQ, spin_eq, zero_smul,
    zero_add, zero_mul, zero_sub, B, sub_mulVec, smul_mulVec, one_mulVec, C_mulVec,
    sub_eq_add_neg, cross_anticomm, dotProduct_comm]

theorem adj_inv (x : V4 F) (u : V3 F) :
    imQ (mul (mul (bar (quat x)) (packQ u 0)) (quat x)) =
      (B x * B x + nn (spatial x)) *ᵥ u := by
  have h : mul (bar (quat x)) (packQ u 0) = packQ (B x *ᵥ u) (spatial x ⬝ᵥ u) := by
    simp only [mul, bar, quat, imQ_packQ, reQ_packQ, spin_eq, zero_smul, add_zero,
      mul_zero, zero_add, B, add_mulVec, neg_mulVec, smul_mulVec, one_mulVec, C_mulVec,
      sub_eq_add_neg, map_neg, LinearMap.neg_apply, neg_dotProduct, neg_neg]
  rw [h, mul, quat, imQ_packQ, imQ_packQ, imQ_packQ, reQ_packQ, reQ_packQ, spin_eq,
    add_mulVec, nn, outer_mulVec, ← mulVec_mulVec, add_assoc, add_comm]
  congr 1
  generalize B x *ᵥ u = a
  rw [B, sub_mulVec, smul_mulVec, one_mulVec, C_mulVec, sub_eq_add_neg, cross_anticomm]

theorem neg_I_orth : ((-1 : M3 F))ᵀ * -1 = 1 := by
  rw [transpose_neg, transpose_one, neg_mul_neg, one_mul]

variable [LinearOrder F] [IsStrictOrderedRing F]

theorem T_tail (x : V4 F) : (axes x)ᵀ *ᵥ tail x = tail x := by
  calc
    _ = (axes x)ᵀ *ᵥ axes x *ᵥ tail x := by rw [axes_tail]
    _ = _ := by rw [mulVec_mulVec, axes_t_mul, one_mulVec]

theorem B_B (x : V4 F) :
    B x * B x + nn (spatial x) = (axes x)ᵀ * (axes x)ᵀ := by
  rw [B_eq, sub_mul, mul_sub, mul_sub, nn, nn, spatial,
    Matrix.mul_smul, Matrix.smul_mul, Matrix.smul_mul, Matrix.mul_smul,
    mul_vecMulVec, vecMulVec_mul, vecMulVec_mul_vecMulVec, T_tail, vecMul_transpose,
    axes_tail, smul_vecMulVec, vecMulVec_smul, vecMulVec_smul, f]
  have h := factor_cancel (tail x)
  match_scalars
  · ring
  linear_combination factor (tail x) * h

omit [LinearOrder F] [IsStrictOrderedRing F] in
theorem quat_inv (x : V4 F) : quat (transform 0 (-1) x) = bar (quat x) := by
  rw [bar, quat, quat, imQ_packQ, reQ_packQ, z_transform neg_I_orth,
    spatial_transform neg_I_orth, neg_mulVec, one_mulVec]

theorem frameRot_neg (x : V4 F) :
    frameRot (-1) x = border (- ((axes x)ᵀ * (axes x)ᵀ)) := by
  have h : (-1 : M3 F).det = -1 := by rw [det_neg, det_one, Fintype.card_fin]; ring
  rw [frameRot_rev neg_I_orth h, neg_mul, one_mul]

theorem frameRot_entry (x : V4 F) :
    frameRot (-1) x = border (- Matrix.of fun i j =>
      imQ (mul (mul (bar (quat x)) (packQ (Pi.single j 1) 0)) (quat x)) i) := by
  simp only [adj_inv, B_B, mulVec_single_one, frameRot_neg]
  rfl

/-! ## Mirror in the collar -/

section
open Collar.Proof

variable {y : F} (hy : |y| < 2) {w : V3 F} (hw : w ⬝ᵥ w = 1)
include hy hw

theorem f_rad (t : F) :
    f (pt y t w) * Collar.rad y = (1-y^2/4) / co y := by
  rw [f, pt, tail_put, eq_div_iff (Collar.Proof.co_pos _).ne',
    mul_comm _ (Collar.rad _), mul_assoc, mul_comm _ (co _), factor_pt hy hw, scale_rad hy]

theorem f_slope (t : F) :
    f (pt y t w) * Collar.slope y = (-1) / co y := by
  rw [f, pt, tail_put, eq_div_iff (Collar.Proof.co_pos _).ne',
    mul_comm _ (Collar.slope _), mul_assoc, mul_comm _ (co _), factor_pt hy hw, scale_slope hy]

theorem pt_spatial (t : F) :
    spatial (pt y t w) = ((1-y^2/4) / co y) • w := by
  rw [← f_rad hy hw t, mul_smul, spatial, f, pt, tail_put]

theorem mirror_pt_coord (t : F) :
    spatial (pt (-y) t w) = spatial (pt y t w) ∧
    z (pt (-y) t w) = -(z (pt y t w)) := by
  have hn : |-y| < 2 := (abs_neg y).trans_lt hy
  have hc : co (-y) = co y := by rw [co, co, neg_sq]
  refine ⟨by rw [pt_spatial hn hw, pt_spatial hy hw, neg_sq, hc], ?_⟩
  apply mul_left_cancel₀ (Collar.Proof.co_pos y).ne'
  rw [mul_neg, Collar.Proof.z_pt hy hw, ← hc, Collar.Proof.z_pt hn hw]

omit hy hw [LinearOrder F] [IsStrictOrderedRing F] in
theorem axes_eq (x : V4 F) :
    axes x = z x • 1 + crossMat (spatial x) + f x • nn (tail x) := by
  rw [axes, spatial, C_smul, f, smul_add, add_comm ( _ • nn _), add_assoc]

omit hy [LinearOrder F] [IsStrictOrderedRing F] in
theorem nn_pt (y t : F) : nn (tail (pt y t w)) * proj w = 0 := by
  rw [pt, tail_put, nn, smul_vecMulVec, vecMulVec_smul, ← nn, Matrix.smul_mul,
    Matrix.smul_mul, nn_proj hw, smul_zero, smul_zero]

theorem axes_neg (t : F) :
    axes (pt (-y) t w) * proj w = -((axes (pt y t w))ᵀ * proj w) := by
  obtain ⟨h₁,h₂⟩ := mirror_pt_coord hy hw t
  rw [axes_eq, axes_eq, transpose_add, transpose_smul, transpose_add,
    transpose_smul, transpose_one, C_transpose, nn_transpose, h₁, h₂,
    add_mul, Matrix.smul_mul, nn_pt hw, smul_zero, add_zero]
  conv_rhs => rw [add_mul, Matrix.smul_mul, nn_pt hw, smul_zero, add_zero]
  rw [neg_smul, ← neg_mul, neg_add, neg_neg]

omit hw in
theorem axes_w (t : F) (w : V3 F) : axes (pt y t w) *ᵥ w = w := by
  have h := axes_tail (pt y t w)
  have hq : tail (pt y t w) = Collar.rad y • w := tail_put ..
  rw [hq, mulVec_smul] at h
  exact smul_right_injective _ (Collar.Proof.rad_pos hy).ne' h

theorem co_pt (t : F) :
    coframe (pt y t w) * Collar.frame y w =
      block 0 w ((-1/co y) • w)
        (((1-y^2/4)/co y) • (axes (pt y t w) * proj w)) := by
  rw [← f_slope hy hw t, ← f_rad hy hw t, f, coframe, border, Collar.frame, block_mul,
    smul_mulVec, mulVec_smul, axes_w hy, Matrix.smul_mul, Matrix.mul_smul,
    smul_smul, smul_smul]
  simp

omit hy hw [LinearOrder F] [IsStrictOrderedRing F] in
theorem block_diag (w v : V3 F) (d : M3 F) :
    block 0 w v d * diagonal (put (-1) 1) = block 0 w (-v) d := by
  ext i j
  rw [mul_diagonal]
  cases i using Fin.cases <;> cases j using Fin.cases <;>
    simp [block_zero, block_succ, put_zero, put_succ]

theorem mirror_frame_aux (t : F) :
    coframe (pt (-y) t w) * Collar.frame (-y) w =
      frameRot (-1) (pt y t w) *
        (coframe (pt y t w) * Collar.frame y w) * diagonal (put (-1) 1) := by
  have ha : (axes (pt y t w))ᵀ *ᵥ w = w := by
    calc
      _ = (axes (pt y t w))ᵀ *ᵥ axes (pt y t w) *ᵥ w := by rw [axes_w hy]
      _ = _ := by rw [mulVec_mulVec, axes_t_mul, one_mulVec]
  have hc : co (-y) = co y := by rw [co, co, neg_sq]
  rw [co_pt ((abs_neg _).trans_lt hy) hw, co_pt hy hw, hc, neg_sq, axes_neg hy hw,
    frameRot_neg, Matrix.mul_assoc, block_diag, border, block_mul]
  rw [neg_mulVec, mulVec_neg, neg_neg, mulVec_smul, ← mulVec_mulVec, ha, ha,
    Matrix.mul_smul, neg_mul, ← mul_assoc, mul_assoc ((axes _)ᵀ) ((axes _)ᵀ),
    axes_t_mul, mul_one]
  simp

end

/-! ## Jacobian of the sphere parametrization -/

open Cal

omit [LinearOrder F] [IsStrictOrderedRing F] in
theorem frame_col (x : V4 F) (i : Fin 4) :
    (frame x).col i = put ((Pi.single i 1 : V4 F) 0)
      ((f x)⁻¹ • ((axes x)ᵀ *ᵥ b i)) := by
  let u : V4 F := Pi.single i 1
  calc
    _ = frame x *ᵥ put (u 0) (tail u) := by rw [put_tail]; unfold u; rw [mulVec_single_one]
    _ = _ := by rw [frame, border_vec, smul_mulVec]; rfl

variable [Streets F] [Spots F F] [City F] [Laws F F]

theorem jac_spatial (x u : V4 F) :
    Jac spatial x *ᵥ u = f x • tail u + (v x ⬝ᵥ u) • tail x := by
  induction u using Pi.single_induction with
  | zero =>
    rw [mulVec_zero, dotProduct_zero, zero_smul, add_zero,
      show tail (0 : V4 F) = 0 from rfl, smul_zero]
  | add a b ha hb =>
    rw [mulVec_add, ha, hb, dotProduct_add, add_smul,
      show tail (a+b) = tail a + tail b from rfl, smul_add, add_add_add_comm]
  | single i m =>
    have hu : (Pi.single i m : V4 F) = m • Pi.single i 1 := by
      funext j
      by_cases j = i <;> simp [*]
    rw [hu, mulVec_smul, dotProduct_smul,
      show tail (m • Pi.single i 1) = m • b i from rfl, mulVec_single_one]
    change m • Ext.EE.Spot.dv spatial x i = _
    rw [dv_spatial, du, smul_add, dotProduct_single, mul_one,
      smul_eq_mul, mul_smul, smul_comm m (f x)]

theorem nice_quat (x : V4 F) : niceV quat x := by
  intro i
  fin_cases i
  · exact nice_spatial x 0
  · exact nice_spatial x 1
  · exact nice_spatial x 2
  · exact Collar.Proof.nice_z x

theorem jac_quat (x u : V4 F) :
    Jac quat x *ᵥ u = packQ (Jac spatial x *ᵥ u) (v x ⬝ᵥ u) := by
  have h : Jac quat x 3 = v x := funext fun j => D_z x j
  funext i
  fin_cases i
  · rfl
  · rfl
  · rfl
  · exact congrArg (· ⬝ᵥ u) h

theorem jac_quat_frame (x : V4 F) (i : Fin 4) :
    Jac quat x *ᵥ (frame x).col i = mul (packQ (b i) 0) (quat x) := by
  have hv : v x ⬝ᵥ (frame x).col i = -(spatial x ⬝ᵥ b i) := by
    change (v x ᵥ* frame x) i = _
    rw [v_frame, put_eval, neg_dotProduct]
  rw [jac_quat, mul_basis, jac_spatial, hv]
  congr 1
  rw [frame_col, tail_put, smul_smul, mul_inv_cancel₀ (f_pos x).ne', one_smul,
    B_eq, sub_mulVec, smul_mulVec, nn, outer_mulVec,
    smul_smul, spatial, smul_dotProduct, neg_smul, smul_eq_mul]
  rw [sub_eq_add_neg, f]

/-! ## Real cylinder -/

theorem val_unstereo (x : V 4) :
    (ESU.stereo.symm x).2.1 = quat x := by
  rw [ESU.stereo_symm, sph.val_stereo_symm, sph.param, show sph.sign true = 1 from rfl, one_mul]
  funext i
  fin_cases i <;> rfl

theorem fst_unstereo (x : V 4) : (ESU.stereo.symm x).1 = x 0 := by
  rw [ESU.stereo_symm]

theorem incl_inj (p : ESU) : Function.Injective (mderiv ESU ESU.incl p) := by
  intro u v h
  rw [ESU.mderiv_incl, ESU.mderiv_incl, Prod.mk.injEq] at h
  have k := congrArg (sph.coframe p.2 *ᵥ ·) h.2
  dsimp only at k
  rw [sph.coframe_frame, sph.coframe_frame] at k
  funext i
  cases i using Fin.cases
  · exact h.1
  · exact congrFun k _

theorem frame_unstereo (x : V 4) :
    jac (flat 4) ESU ESU.stereo.symm x * frame x = ESU.frame (ESU.stereo.symm x) := by
  have hi : ESU.incl ∘ ESU.stereo.symm = fun x => (x 0, quat x) :=
    funext fun x => Prod.ext (fst_unstereo x) (val_unstereo x)
  have hd := (niceV_real.mp (nice_quat x)).differentiableAt
  have hj : jacmat quat x = Jac quat x := by
    ext i j
    exact (nice_quat x).fderiv_D j i
  suffices ∀ i, jac (flat 4) ESU ESU.stereo.symm x *ᵥ (frame x).col i =
      (ESU.frame (ESU.stereo.symm x)).col i from
    Matrix.ext fun j i => congrFun (this i) j
  intro i
  apply incl_inj (ESU.stereo.symm x)
  rw [← mderiv_comp x ESU.cm_incl.cmAt ESU.cd_stereo_symm.cdAt, hi, mderiv_flat,
    ((hasFDerivAt_apply 0 x).prodMk hd.hasFDerivAt).fderiv]
  conv_rhs => rw [← mulVec_single_one, ESU.mderiv_incl_fr, S3.basisAt, val_unstereo]
  rw [ContinuousLinearMap.prod_apply, ← jacmat_mulVec, hj, jac_quat_frame, frame_col]
  rfl

theorem coframe_unstereo (x : V 4) :
    ESU.coframe (ESU.stereo.symm x) * jac (flat 4) ESU ESU.stereo.symm x = coframe x := by
  conv_lhs => rw [← mul_one (jac _ _ _ _), ← frame_co x]
  rw [← Matrix.mul_assoc (jac _ _ _ _), frame_unstereo,
    ← Matrix.mul_assoc, ESU.coframe_mul_frame, one_mul]

theorem Ederiv_unstereo {E : Type} [NormedAddCommGroup E] [NormedSpace ℝ E]
    {f : ESU → E} {x : V 4} (hf : CmAt ESU 1 f (ESU.stereo.symm x)) (i : Fin 4) :
    Ederiv i f (ESU.stereo.symm x) =
      fderiv ℝ (f ∘ ESU.stereo.symm) x ((frame x).col i) := by
  rw [← mderiv_flat, mderiv_comp x hf ESU.cd_stereo_symm.cdAt,
    ← mulVec_single_one, mulVec_mulVec, frame_unstereo, mulVec_single_one]
  rfl

theorem frame_sum {R : Type} [Field R] [LinearOrder R] [IsStrictOrderedRing R]
    (x : V4 R) (i : Fin 4) :
    Pi.single i 1 = ∑ j, coframe x j i • (frame x).col j := by
  conv_lhs => rw [← one_mulVec (Pi.single i 1 : V4 R), ← frame_co x]
  funext r
  rw [mulVec_single_one, col_apply, Matrix.mul_apply, Finset.sum_apply]
  exact Finset.sum_congr rfl fun _ _ => mul_comm _ _

theorem D_unstereo {E : Type} [NormedAddCommGroup E] [NormedSpace ℝ E]
    {f : ESU → E} {x : V 4} (hf : CmAt ESU 1 f (ESU.stereo.symm x)) (i : Fin 4) :
    Cal.D i (f ∘ ESU.stereo.symm) x =
      ∑ j, coframe x j i • Ederiv j f (ESU.stereo.symm x) := by
  rw [Cal.D_real, frame_sum x i]
  simp only [map_sum, map_smul, Ederiv_unstereo hf]

theorem frame_stereo {p : ESU} (hp : p ∈ ESU.stereo.source) :
    jac ESU (flat 4) ESU.stereo p * ESU.frame p = frame (ESU.stereo p) := by
  have h := frame_unstereo (ESU.stereo p)
  rw [ESU.stereo.left_inv hp, ESU.isChart_stereo.jac_symm hp] at h
  rw [← h, ← Matrix.mul_assoc, mul_nonsing_inv, one_mul]
  exact isUnit_iff_ne_zero.mpr (ESU.isChart_stereo.det_jac_ne hp)

theorem mirror_pt {y : ℝ} (hy : |y| < 2) {w : V3 ℝ} (hw : w ⬝ᵥ w = 1) (t : ℝ) :
    ESU.mirror (ESU.stereo.symm (pt y t w)) =
      ESU.stereo.symm (pt (-y) t w) := by
  refine Prod.ext ?_ (Subtype.ext ?_)
  · change (ESU.stereo.symm _).1 = _
    rw [fst_unstereo, fst_unstereo]; rfl
  · change -bar (ESU.stereo.symm _).2.1 = _
    obtain ⟨h₁,h₂⟩ := mirror_pt_coord hy hw t
    rw [val_unstereo, val_unstereo, bar, quat, quat, imQ_packQ, reQ_packQ, h₁, h₂]
    funext i
    fin_cases i
    · exact neg_neg _
    · exact neg_neg _
    · exact neg_neg _
    · rfl

theorem frameRot_inv (x : V 4) :
    frameRot (-1) x = ESU.mirrorRot (ESU.stereo.symm x) := by
  rw [ESU.mirrorRot, S3.rotate]
  simp only [S3.adj, inv_inv]
  rw [frameRot_entry]
  have hb (A : M3 ℝ) : ESU.spatialBlock A = border A := by
    ext i j
    fin_cases i <;> fin_cases j <;> rfl
  rw [← val_unstereo, hb]
  rfl

theorem mirror_frame {y : ℝ} (hy : |y| < 2) {w : V3 ℝ} (hw : w ⬝ᵥ w = 1) (t : ℝ) :
    coframe (pt (-y) t w) * Collar.frame (-y) w =
      ESU.mirrorRot (ESU.stereo.symm (pt y t w)) *
        (coframe (pt y t w) * Collar.frame y w) * diagonal (put (-1) 1) := by
  rw [← frameRot_inv]
  exact mirror_frame_aux hy hw t

theorem unstereo_inversion (x : V 4) :
    ESU.stereo.symm (transform 0 (-1) x) = ESU.inversion (ESU.stereo.symm x) := by
  refine Prod.ext ?_ (Subtype.ext ?_)
  · change _ = (ESU.stereo.symm x).1
    rw [fst_unstereo, fst_unstereo, transform, put_zero, add_zero]
  · change _ = bar (ESU.stereo.symm x).2.1
    rw [val_unstereo, val_unstereo, quat_inv]

end Hyp.Proof
end
section
namespace Hyp

public theorem makeRealAPI : RealAPI where
  val_unstereo := Proof.val_unstereo
  frame_unstereo := Proof.frame_unstereo
  coframe_unstereo := Proof.coframe_unstereo
  Ederiv_unstereo := Proof.Ederiv_unstereo
  D_unstereo := Proof.D_unstereo
  frameRot_inv := Proof.frameRot_inv
  unstereo_inversion := Proof.unstereo_inversion
  frame_stereo := Proof.frame_stereo
  mirror_pt := Proof.mirror_pt
  mirror_frame := Proof.mirror_frame

scoped[OAI.MathematicalPhysics.VacuumCollapse.SmoothBranching.Assembly.Main] attribute [instance] SmoothBranching.ADS.Hyp.makeRealAPI

end Hyp
end

section
namespace Hyp.Proof

open ZoomCalc Cal Collar Matrix
variable [Zoom]

/-! ## Zoom-field cylinder -/

theorem val_kUnstereo (x : V4 K) : (KESU.unstereo x).2.1 = quat x := by
  rw [KESU.unstereo, KSph.unstereo_val]

  rw [show KSph.sign true = 1 from rfl, one_mul]
  funext i
  fin_cases i <;> rfl

theorem kUnstereo_inversion (x : V4 K) :
    KESU.unstereo (transform 0 (-1) x) = KESU.inversion (KESU.unstereo x) := by
  refine Prod.ext ?_ (Subtype.ext ?_)
  · change x 0 + 0 = x 0
    exact add_zero _
  · change _ = bar (KESU.unstereo x).2.1
    rw [val_kUnstereo, val_kUnstereo, quat_inv]

theorem mirror_pt_k {y : K} (hy : |y| < 2) {w : V3 K} (hw : w ⬝ᵥ w = 1) (t : K) :
    KESU.mirror (KESU.unstereo (pt y t w)) = KESU.unstereo (pt (-y) t w) := by
  refine Prod.ext rfl (Subtype.ext ?_)
  change -bar (KESU.unstereo _).2.1 = _
  obtain ⟨h₁,h₂⟩ := mirror_pt_coord hy hw t
  rw [val_kUnstereo, val_kUnstereo, bar, quat, quat, imQ_packQ, reQ_packQ, h₁, h₂]
  funext i
  fin_cases i
  · exact neg_neg _
  · exact neg_neg _
  · exact neg_neg _
  · rfl

theorem frameRot_inv_k (x : V4 K) :
    frameRot (-1) x = KESU.mirrorRot (KESU.unstereo x) := by
  have hb (A : M3 K) : KESU.spatialBlock A = border A := by
    ext i j
    fin_cases i <;> fin_cases j <;> rfl
  rw [frameRot_entry, ← val_kUnstereo, KESU.mirrorRot, KS3.rotate, hb]
  simp only [KS3.adj, inv_inv]
  rfl

theorem mirror_frame_k {y : K} (hy : |y| < 2) {w : V3 K} (hw : w ⬝ᵥ w = 1) (t : K) :
    coframe (pt (-y) t w) * Collar.frame (-y) w =
      KESU.mirrorRot (KESU.unstereo (pt y t w)) *
        (coframe (pt y t w) * Collar.frame y w) * diagonal (put (-1) 1) := by
  rw [← frameRot_inv_k]
  exact mirror_frame_aux hy hw t

theorem circleLaw [ElemTheory] : CircleLaw K where
  cos_add := K.cos_add
  sin_add := K.sin_add
  sin_sq_add_cos_sq := K.sin_sq_add_cos_sq
  nice_cos x := (niceAt_zoom (f := K.cos) (t := x ())).mpr ⟨_, hol_cos _⟩
  nice_sin x := (niceAt_zoom (f := K.sin) (t := x ())).mpr ⟨_, hol_sin _⟩
  D_cos x := by
    change Cal.dot K.cos (x ()) = -K.sin (x ())
    rw [dot_zoom, (hasDifZ_cos _ _).difZ, mul_one]
  D_sin x := by
    change Cal.dot K.sin (x ()) = K.cos (x ())
    rw [dot_zoom, (hasDifZ_sin _ _).difZ, mul_one]

def ku (x : V4 K) : K × V4 K := (x 0, (KESU.unstereo x).2.1)

theorem ku_eq : ku = fun x => (x 0, quat x) :=
  funext fun _ => Prod.ext rfl (val_kUnstereo _)

variable [Cal.ZoomTheory]

theorem difZ_quat (x u : V4 K) :
    difZ quat x u = Jac quat x *ᵥ u := by
  have h := nice_quat x
  rw [ZoomTheory.difZ_eq_sum_D ((niceV_zoom.mp h))]
  funext i
  rw [Finset.sum_apply]
  simp only [mulVec, dotProduct]
  exact Finset.sum_congr rfl fun j _ => by
    rw [Pi.smul_apply, ZoomTheory.D_pi h, smul_eq_mul, mul_comm]
    rfl

variable [ArcTheory]

theorem frame_kUnstereo (x : V4 K) (i : Fin 4) :
    difZ ku x ((frame x).col i) = kEframe i (KESU.unstereo x) := by
  have h := niceV_zoom.mp (nice_quat x)
  rw [ku_eq, (HolAt.id.apply 0).difZ_pair h, difZ_quat,
    HolAt.id.difZ_apply, difZ_id,
    jac_quat_frame, frame_col, put_zero]
  cases i using Fin.cases
  · have hb : b (F := K) 0 = 0 := by
      funext j
      simp [b, tail]
    rw [hb, mul_basis, mulVec_zero, dotProduct_zero, neg_zero, Pi.single_eq_same]
    exact Prod.ext rfl (funext fun j => by fin_cases j <;> rfl)
  · rename_i i
    have hb : b (F := K) i.succ = Pi.single i 1 := by
      funext j
      simp [b, tail, Pi.single_apply]
    rw [hb, ← val_kUnstereo, Pi.single_eq_of_ne (Ne.symm (Fin.succ_ne_zero i))]
    rfl

variable [KmanTheory]

theorem kEderiv_unstereo {E : Type} [AddCommGroup E] [Module K E] [Prices E]
    [Arcs E] [Cart E] {f : KESU → E} {x : V4 K}
    (hf : HolAt (f ∘ KESU.unstereo) x) (i : Fin 4) :
    kEderiv i f (KESU.unstereo x) =
      difZ (f ∘ KESU.unstereo) x ((frame x).col i) := by
  let proj (z : K × V4 K) : KESU := (z.1, KSph.toSph z.2)
  have hproj (y : V4 K) : proj (ku y) = KESU.unstereo y :=
    Prod.ext rfl (KSph.toSph_val_self _)
  have ht : HolAt (fun u : V4 K => (KSph.toSph u).1) (ku x).2 := by
    have hh : HolAt KSph.toSph (ku x).2 := by
      refine ⟨0, (hol_toSph _ 0).mono fun y hy => ?_⟩
      have he : ExactPrice 0 (ku x).2 := exactPrice_ksph_val _
      exact add_sub_cancel (ku x).2 y ▸ he.add (mem_disc.mp hy)
    exact hh
  have hq : HolAt (fun z => (proj z).2.1) (ku x) := ht.comp HolAt.id.snd
  let d z := KSph.denom true (proj z).2
  have hd : HolAt d (ku x) := (HolAt.const 1).add ((HolAt.const _).mul (hq.apply _))
  have hn : d (ku x) ≠ 0 := by
    unfold d
    rw [hproj, KESU.unstereo, KSph.denom_unstereo]
    exact (KSph.factor_pos _).ne'
  have hs : HolAt (fun z => KESU.stereo (proj z)) (ku x) := by
    rw [holAt_pi_iff]
    intro j
    cases j using Fin.cases
    · exact HolAt.id.fst
    · simp only [KESU.stereo, vecT_succ]
      exact (hd.inv hn).mul (hq.apply _)
  have he : HolAt (f ∘ proj) (ku x) := by
    have hf' : HolAt (f ∘ KESU.unstereo) (KESU.stereo (proj (ku x))) := by
      rwa [hproj, KESU.stereo_unstereo]
    refine (hf'.comp (f := fun z => KESU.stereo (proj z)) hs).congr ?_
    obtain ⟨p,hp⟩ := exists_exact hn
    obtain ⟨r,hr⟩ := hd.contAtZ p
    filter_upwards [disc_mem_nhdsZ r] with z hz
    have hdz := (hp.add (mem_disc.mp (hr hz))).ne_zero
    rw [add_sub_cancel] at hdz
    change 1 + 1 * (proj z).z ≠ 0 at hdz
    rw [one_mul] at hdz
    exact congrArg f ((proj z).unstereo_stereo hdz)
  have hu : HolAt ku x := by
    rw [ku_eq]
    exact (HolAt.id.apply 0).pair (niceV_zoom.mp (nice_quat x))
  change difZ (f ∘ proj) (ku x) _ = _
  rw [← frame_kUnstereo, ← he.difZ_comp hu]
  simp only [Function.comp_def, hproj]

theorem D_kUnstereo {E : Type} [AddCommGroup E] [Module K E] [Prices E]
    [Arcs E] [Cart E] {f : KESU → E} {x : V4 K}
    (hf : HolAt (f ∘ KESU.unstereo) x) (i : Fin 4) :
    Cal.D i (f ∘ KESU.unstereo) x =
      ∑ j, coframe x j i • kEderiv j f (KESU.unstereo x) := by
  rw [D_zoom, frame_sum x i, hf.difZ_dir_sum]
  simp only [hf.difZ_dir_smul, kEderiv_unstereo hf]

end Hyp.Proof
end

section
namespace Hyp

open ZoomCalc

public theorem makeZoomAPI [ElemTheory] [ArcTheory] [Cal.ZoomTheory] [KmanTheory] : ZoomAPI where
  circleLaw := Proof.circleLaw
  val_kUnstereo := Proof.val_kUnstereo
  frame_kUnstereo := Proof.frame_kUnstereo
  kEderiv_unstereo := Proof.kEderiv_unstereo
  D_kUnstereo := Proof.D_kUnstereo
  frameRot_inv_k := Proof.frameRot_inv_k
  kUnstereo_inversion := Proof.kUnstereo_inversion
  mirror_pt_k := Proof.mirror_pt_k
  mirror_frame_k := Proof.mirror_frame_k

scoped[OAI.MathematicalPhysics.VacuumCollapse.SmoothBranching.Assembly.Main] attribute [instance] SmoothBranching.ADS.Hyp.makeZoomAPI

end Hyp
end

/-! ## Cylinder screw -/

section
namespace Collar.Rot

open Hyp Cal Cal.Circle Matrix Filter Ext.EE.Spot

variable {F : Type} [Field F] [LinearOrder F] [IsStrictOrderedRing F] [Algebra ℚ F]
  [Streets F] [Spots F F] [City F] [Laws F F] [Cal.Circle F] [CircleLaw F]

-- Match signatures of contract

set_option linter.unusedSectionVars false

theorem cross_mulVec (ω x : V3 F) : crossMat ω *ᵥ x = spin ω x := by
  rw [Hyp.Proof.C_mulVec, Hyp.Proof.spin_eq]

/-! ### Angle group -/

theorem cos_sub (x y : F) :
    cos (x-y) = cos x * cos y + sin x * sin y := by
  conv_rhs => rw [← sub_add_cancel x y, CircleLaw.cos_add, CircleLaw.sin_add]
  linear_combination - cos (x-y) * CircleLaw.sin_sq_add_cos_sq y

theorem sin_sub (x y : F) :
    sin (x-y) = sin x * cos y - cos x * sin y := by
  conv_rhs => rw [← sub_add_cancel x y, CircleLaw.cos_add, CircleLaw.sin_add]
  linear_combination - sin (x-y) * CircleLaw.sin_sq_add_cos_sq y

theorem cos_zero : cos (0 : F) = 1 := by
  simpa only [sub_self, ← sq, add_comm (cos (0 : F) ^ 2), CircleLaw.sin_sq_add_cos_sq]
    using cos_sub (0:F) 0

theorem sin_zero : sin (0 : F) = 0 := by
  simpa only [sub_self, mul_comm (cos (0 : F))] using sin_sub (0:F) 0

theorem cos_neg (x : F) : cos (-x) = cos x := by
  rw [← zero_sub, cos_sub, cos_zero, sin_zero, one_mul, zero_mul, add_zero]

theorem sin_neg (x : F) : sin (-x) = -sin x := by
  rw [← zero_sub, sin_sub, cos_zero, sin_zero, one_mul, zero_mul, zero_sub]

abbrev C (ω : V3 F) : M3 F := crossMat (unit ω)

theorem radius_C (ω : V3 F) : radius ω • C ω = crossMat ω := by
  rw [C, ← Hyp.Proof.C_smul, Proof.radius_smul_unit]

theorem C_zero : C (0 : V3 F) = 0 := by
  rw [C, unit, smul_zero, Hyp.Proof.crossMat_eq, map_zero, map_zero]

theorem C_cube (ω : V3 F) : C ω * (C ω * C ω) = -C ω := by
  by_cases h : ω = 0
  · rw [h, C_zero, zero_mul, neg_zero]
  · rw [C, Hyp.Proof.C_sq, Proof.dot_unit h, one_smul, mul_sub, Hyp.Proof.C_nn,
      mul_one, zero_sub]

theorem rotation_eq (ω : V3 F) (t : F) :
    rotation ω t = 1 + sin (radius ω * t) • C ω +
      (1 - cos (radius ω * t)) • (C ω * C ω) := rfl

theorem rotation_zero (ω : V3 F) : rotation ω 0 = 1 := by
  rw [rotation_eq, mul_zero, cos_zero, sin_zero, sub_self, zero_smul, zero_smul,
    add_zero, add_zero]

theorem rotation_zero_axis (t : F) : rotation 0 t = 1 := by
  rw [rotation_eq, C_zero, zero_mul, smul_zero, smul_zero, add_zero, add_zero]

theorem rotation_neg (ω : V3 F) (t : F) : rotation ω (-t) = (rotation ω t)ᵀ := by
  simp only [rotation_eq, C, transpose_add, transpose_smul, transpose_mul, transpose_one,
    Hyp.Proof.C_transpose, mul_neg, neg_mul, neg_neg, sin_neg, cos_neg, neg_smul, smul_neg]

theorem rotation_add (ω : V3 F) (t s : F) :
    rotation ω (t+s) = rotation ω t * rotation ω s := by
  rw [rotation_eq, rotation_eq, rotation_eq, mul_add (radius ω),
    CircleLaw.sin_add, CircleLaw.cos_add]
  conv_rhs =>
    simp only [mul_add, add_mul, Matrix.smul_mul, Matrix.mul_smul, one_mul, mul_one]
  simp only [mul_assoc (C ω), C_cube, mul_neg]
  module

theorem rotation_axis (ω : V3 F) (t : F) : rotation ω t *ᵥ ω = ω := by
  have h : C ω *ᵥ ω = 0 := by
    rw [C, unit, Hyp.Proof.C_smul, smul_mulVec, Hyp.Proof.C_mulVec,
      cross_self, smul_zero]
  rw [rotation_eq, add_mulVec, add_mulVec, one_mulVec, smul_mulVec, smul_mulVec,
    ← mulVec_mulVec, h, mulVec_zero, smul_zero, smul_zero, add_zero, add_zero]

theorem rotation_orth (ω : V3 F) (t : F) : (rotation ω t)ᵀ * rotation ω t = 1 := by
  rw [← rotation_neg, ← rotation_add, neg_add_cancel, rotation_zero]

theorem det_rotation (ω : V3 F) (t : F) : (rotation ω t).det = 1 := by
  rw [← add_halves t, rotation_add, det_mul]
  have h := congrArg det (rotation_orth ω (t/2))
  rwa [det_one, det_mul, det_transpose] at h

theorem rotation_cross (ω : V3 F) (t : F) :
    rotation ω t * crossMat ω = crossMat ω * rotation ω t := by
  rw [← radius_C, Matrix.mul_smul, Matrix.smul_mul, rotation_eq]
  simp only [mul_add, add_mul, Matrix.smul_mul, Matrix.mul_smul, one_mul, mul_one,
    mul_assoc (C ω)]

theorem rotation_neg_axis (ω : V3 F) (t : F) :
    rotation (-ω) t = rotation ω (-t) := by
  have hr : radius (-ω) = radius ω := by
    rw [radius, neg_dotProduct, dotProduct_neg, neg_neg]
    rfl
  have hc : C (-ω) = -C ω := by rw [C, unit, hr, smul_neg, Hyp.Proof.C_neg]; rfl
  rw [rotation_eq, rotation_eq, hr, hc, neg_mul_neg, mul_neg, cos_neg, sin_neg,
    smul_neg, neg_smul]

theorem rotation_smul_pos (ω : V3 F) {s : F} (hs : 0 < s) (t : F) :
    rotation (s • ω) t = rotation ω (s * t) := by
  rw [rotation_eq, rotation_eq, Proof.radius_smul, abs_of_pos hs,
    C, Proof.unit_smul hs, mul_comm s, mul_assoc]

theorem rotation_smul (ω : V3 F) (s t : F) :
    rotation (s • ω) t = rotation ω (s * t) := by
  rcases lt_trichotomy s 0 with h|rfl|h
  · rw [← neg_neg s, neg_smul, rotation_neg_axis, rotation_smul_pos ω (neg_pos.mpr h),
      neg_mul, mul_neg, neg_neg, neg_neg]
  · rw [zero_smul, rotation_zero_axis, zero_mul, rotation_zero]
  · exact rotation_smul_pos ω h t

theorem dot_rotation_pair (ω : V3 F) (t : F) :
    niceAtM (rotation ω) t ∧ dotM (rotation ω) t = crossMat ω * rotation ω t := by
  have ht : niceAt (fun s => radius ω * s) t := (niceAt.const _).mul niceAt.id
  have hs := (Hyp.Proof.niceAt_sin _).comp ht
  have hc₀ := (Hyp.Proof.niceAt_cos _).comp ht
  have hc := (niceAt.const 1).sub hc₀
  have a := (niceAtM.const (C ω)).smul hs
  have b := (niceAtM.const (C ω * C ω)).smul hc
  have h := (niceAtM.const 1).add a
  refine ⟨h.add b, ?_⟩
  rw [show rotation ω = _ from funext (rotation_eq ω),
    dotM_add h b, dotM_add (niceAtM.const 1) a, dotM_const, zero_add,
    dotM_smul hs (niceAtM.const _), dotM_smul hc (niceAtM.const _),
    dotM_const, smul_zero, add_zero, dotM_const, smul_zero, add_zero,
    dot_comp (Hyp.Proof.niceAt_sin _) ht, dot_sub (niceAt.const _) hc₀, dot_const,
    dot_comp (Hyp.Proof.niceAt_cos _) ht, Hyp.Proof.dot_sin, Hyp.Proof.dot_cos,
    dot_mul (niceAt.const _) niceAt.id, dot_const, dot_id]
  rw [← radius_C, Matrix.smul_mul, mul_add, mul_add, mul_one (C ω), Matrix.mul_smul,
    Matrix.mul_smul, C_cube]
  simp only [smul_eq_mul]
  module

theorem nice_rotation (ω : V3 F) (t : F) :
    niceAtM (rotation ω) t := (dot_rotation_pair ω t).1

theorem dot_rotation (ω : V3 F) (t : F) :
    dotM (rotation ω) t = crossMat ω * rotation ω t :=
  (dot_rotation_pair ω t).2

/-! ### The screw map -/

theorem nice_R (ω : V3 F) (x : V4 F) :
    niceM (fun y => rotation ω (-y 0)) x :=
  fun a b => (nice_rotation ω _ a b).comp_spatial (nice_proj 0).neg

theorem nice_screw (d : F) (ω : V3 F) (x : V4 F) : niceV (screw d ω) x :=
  Proof.nice_put ((nice_const _).mul (nice_proj 0)) ((nice_R ω x).mulVec (Proof.nice_tail x))

theorem dm_R (ω : V3 F) (x : V4 F) (i : Fin 4) :
    dm (fun y => rotation ω (-y 0)) x i =
      -((Pi.single i 1 : V4 F) 0 • (rotation ω (-x 0) * crossMat ω)) := by
  rw [rotation_cross, ← dot_rotation]
  ext a b
  have h := D_comp_scalar (nice_rotation ω _ a b)
    ((nice_proj (x := x) 0).neg) i
  rw [D_neg (nice_proj _), D_proj, neg_smul] at h
  simp only [Pi.single_apply, eq_comm (a := 0) (b := i)]
  exact h

theorem jac_screw (d : F) (ω : V3 F) (x : V4 F) :
    Jac (screw d ω) x = border (rotation ω (-x 0)) * tilt d ω (tail x) := by
  let s (i : Fin 4) : V4 F := Pi.single i 1
  have hv (i : Fin 4) :
      dv (screw d ω) x i =
        (border (rotation ω (-x 0)) * tilt d ω (tail x)) *ᵥ s i := by
    rw [← put_tail (s i), ← mulVec_mulVec, tilt, block_mulVec,
      zero_dotProduct, add_zero, Hyp.Proof.border_vec, one_mulVec]
    funext j
    cases j using Fin.cases
    · change D i (fun y => put _ _ 0) x = _
      simp only [put_zero]
      rw [D_mul (nice_const _) (nice_proj _), D_const, zero_mul, zero_add, D_proj]
      unfold s
      simp only [Pi.single_apply, eq_comm (a := 0) (b := i)]
    · rename_i j
      change D i (fun y => put _ _ j.succ) x = _
      simp only [put_succ]
      change dv (fun y => rotation ω (-y 0) *ᵥ tail y) x i j = _
      rw [dv_mulVec (nice_R _ _) (Proof.nice_tail _), dm_R, Hyp.Proof.dv_tail,
        neg_mulVec, smul_mulVec, ← mulVec_mulVec, cross_mulVec,
        mulVec_add, mulVec_smul, mulVec_neg, smul_neg]
      rfl
  ext j i
  exact (congrFun ((hv i).trans (mulVec_single_one _ i)) j)

theorem det_screw (d : F) (ω : V3 F) (x : V4 F) : (Jac (screw d ω) x).det = 1 + d := by
  rw [jac_screw, det_mul, Proof.det_border, det_rotation, Proof.det_tilt, one_mul]

theorem unscrew_screw {d : F} (hd : 1 + d ≠ 0) (ω : V3 F) (x : V4 F) :
    unscrew d ω (screw d ω x) = x := by
  rw [unscrew, screw, screw, put_zero, tail_put, rotation_smul,
    add_sub_cancel, neg_mul_neg, ← mul_assoc, inv_mul_cancel₀ hd, one_mul,
    mulVec_mulVec, ← rotation_add, add_neg_cancel, rotation_zero, one_mulVec, put_tail]

theorem screw_unscrew {d : F} (hd : 1 + d ≠ 0) (ω : V3 F) (x : V4 F) :
    screw d ω (unscrew d ω x) = x := by
  rw [unscrew, screw, screw, put_zero, tail_put, rotation_smul,
    add_sub_cancel, neg_mul_neg, ← mul_assoc, mul_inv_cancel₀ hd, one_mul,
    mulVec_mulVec, ← rotation_add, neg_add_cancel, rotation_zero, one_mulVec, put_tail]

theorem screw_zero (x : V4 F) : screw 0 0 x = x := by
  rw [screw, add_zero, one_mul, rotation_zero_axis, one_mulVec, put_tail]

theorem radius_screw (d : F) (ω : V3 F) (x : V4 F) :
    radius (tail (screw d ω x)) = radius (tail x) := by
  rw [radius, screw, tail_put, Hyp.Proof.dot_orth (rotation_orth _ _)]
  rfl

theorem screw_transform (d : F) (ω : V3 F) (x : V4 F) :
    screw d ω x = transform (d * x 0) (rotation ω (-x 0)) x := by
  rw [screw, transform, add_mul, one_mul]

theorem z_screw (d : F) (ω : V3 F) (x : V4 F) : z (screw d ω x) = z x := by
  rw [screw_transform, Hyp.Proof.z_transform (rotation_orth _ _)]

theorem screw_pt (d : F) (ω : V3 F) (y t : F) (w : V3 F) :
    screw d ω (pt y t w) = pt y ((1 + d) * t) (rotation ω (-t) *ᵥ w) := by
  rw [screw, pt, put_zero, tail_put, mulVec_smul]
  rfl

theorem rotate_collar {R : M3 F} (h : Rᵀ * R = 1) (y : F) (w : V3 F) :
    border R * frame y w = frame y (R *ᵥ w) * border R := by
  have hw : (R *ᵥ w) ᵥ* R = w := by
    rw [← mulVec_transpose, mulVec_mulVec, h, one_mulVec]
  have hp : R * proj w = proj (R *ᵥ w) * R := by
    rw [proj, proj, mul_sub, sub_mul, mul_one, one_mul, nn, nn, mul_vecMulVec,
      vecMulVec_mul, hw]
  simp [frame, border, block_mul, hw, mulVec_smul, hp]

theorem screw_frame (d : F) (ω : V3 F) (y t : F) {w : V3 F} (hw : w ⬝ᵥ w = 1) :
    Jac (screw d ω) (pt y t w) * frame y w =
      frame y (rotation ω (-t) *ᵥ w) * border (wscrew d ω t w) := by
  rw [jac_screw, pt, put_zero, tail_put, mul_assoc, Proof.tilt_frame hw, ← mul_assoc,
    rotate_collar (rotation_orth _ _), mul_assoc, border_mul, wscrew]

theorem det_wscrew (d : F) (ω : V3 F) (t : F) {w : V3 F} (hw : w ⬝ᵥ w = 1) :
    (wscrew d ω t w).det = 1 + d := by
  rw [wscrew, det_mul, det_rotation, Proof.det_wtilt _ _ hw, one_mul]

/-! ### Shifted background -/

theorem pull_screw (d : F) (ω : V3 F) (x : V4 F) :
    (Jac (screw d ω) x)ᵀ * g (screw d ω x) * Jac (screw d ω) x = shift d ω x := by
  rw [jac_screw, screw_transform, transpose_mul, mul_assoc _ _ (g _), mul_assoc,
    ← mul_assoc _ (border _), Hyp.Proof.g_transform (rotation_orth _ _), ← mul_assoc]
  rfl

theorem det_shift (d : F) (ω : V3 F) (x : V4 F) :
    (shift d ω x).det = -(factor (tail x)^6) * (1 + d)^2 := by
  rw [shift, det_mul, det_mul, det_transpose, Hyp.Proof.det_g, Proof.det_tilt,
    Hyp.Proof.f]
  ring

theorem vol_shift (d : F) (ω : V3 F) (x : V4 F) :
    vol (shift d ω) x = factor (tail x)^3 * |1 + d| := by
  rw [vol, det_shift, rt_mul, rt_sq_abs, rt_neg, show 6=3*2 from rfl, pow_mul,
    rt_sq_abs, abs_of_pos (pow_pos (Hyp.Proof.factor_pos _) _)]

theorem shift_zero : shift 0 0 = (g : V4 F → M4 F) := by
  funext x
  have ht : tilt 0 0 (tail x) = 1 := by
    rw [tilt, Hyp.Proof.spin_eq, map_zero, LinearMap.zero_apply, neg_zero, add_zero]
    exact border_one
  rw [shift, ht, transpose_one, one_mul, mul_one]

theorem shift_tail (d : F) (ω : V3 F) (x : V4 F) :
    shift d ω x *ᵥ put 0 (tail x) = g x *ᵥ put 0 (tail x) := by
  rw [shift, ← mulVec_mulVec, ← mulVec_mulVec, Proof.disk_g, tilt, block_transpose,
    block_mulVec, block_mulVec, block_mulVec, block_mulVec]
  simp only [mul_zero, zero_dotProduct, add_zero, zero_smul, one_mulVec, zero_add,
    smul_mulVec, neg_dotProduct, dotProduct_smul, dotProduct_comm (spin ω (tail x)) (tail x), Proof.dot_spin,
    smul_zero, neg_zero, transpose_one]

theorem radial_shift (d : F) (ω : V3 F) (x : V4 F) : FG.Radial (shift d ω) x := by
  change (shift d ω x - g x) *ᵥ put 0 (tail x) = 0
  rw [sub_mulVec, shift_tail, sub_self]

theorem gamma_shift (d : F) (ω : V3 F) {y : F} (hy : |y| < 2) (t : F)
    {w : V3 F} (hw : w ⬝ᵥ w = 1) :
    FG.gamma (shift d ω) y t w = (wtilt d ω w)ᵀ * tang y w * wtilt d ω w := by
  rw [FG.gamma, show FG.pack (shift d ω) y t w = _ from Proof.col_shift hy hw t d ω]
  ext
  rw [submatrix_apply, border, block_succ, put_succ]

theorem even_coeff {f : F → F} (hf : niceAt f 0) (he : ∀ x, f (-x) = f x) :
    coeff 3 f 0 = 0 := by
  have h := coeff_affine (a := -1) (b := 0) (t := 0) (f := f)
    (by rwa [mul_zero, add_zero]) 3
  simp only [neg_one_mul, add_zero, neg_zero, he, smul_eq_mul] at h
  linear_combination h / 2

theorem coef_three_shift (d : F) (ω : V3 F) (t : F) {w : V3 F} (hw : w ⬝ᵥ w = 1) :
    FG.coef 3 (shift d ω) t w = 0 := by
  let f y := (wtilt d ω w)ᵀ * tang y w * wtilt d ω w
  have h : niceAt (fun y : F => y^2/4) 0 :=
    (niceAt.id.pow 2).div (niceAt.const _) (by norm_num)
  have hf : niceAtM f 0 :=
    ((niceAtM.const _).mul (((niceAtM.const _).smul (((niceAt.const _).add h).pow 2).neg).add
      ((niceAtM.const _).smul (((niceAt.const _).sub h).pow 2)))).mul (niceAtM.const _)
  have he : f =ᶠ[hoodAt 0] (fun y => FG.gamma (shift d ω) y t w) := by
    have h₂ : niceAt (fun _ : F => (2 : F)) 0 := niceAt.const _
    filter_upwards [(h₂.sub niceAt.id).eventually_pos (by norm_num),
      (h₂.add niceAt.id).eventually_pos (by norm_num)] with y hp hn
    exact (gamma_shift d ω (abs_lt.mpr ⟨neg_lt_iff_pos_add.mpr (by rwa [add_comm]),
      sub_pos.mp hp⟩) t hw).symm
  rw [FG.coef, ← coeffM_congr hf he]
  ext i j
  exact even_coeff (hf i j) (fun x => by simp only [f, Proof.tang_neg])

theorem pull_eq (d : F) (ω : V3 F) :
    WAction.pull (screw d ω) (fun _ => 1) g = shift d ω := by
  funext x
  rw [WAction.pull, one_pow, one_smul]
  exact pull_screw d ω x

theorem metric_shift {d : F} (hd : 1 + d ≠ 0) (ω : V3 F) (x : V4 F) :
    IsMetricAt (shift d ω) x := by
  rw [← pull_eq]
  exact WAction.metric_pull (nice_screw _ _ _) (by rwa [det_screw])
    (nice_const _) one_ne_zero (Hyp.Proof.isMetric_g _)

variable [WAction.Theory]

theorem N_wall {m : V4 F → M4 F} {x : V4 F}
    (hz : z x = 0) (hm : IsMetricAt m x)
    (hv : m x *ᵥ vsharp x = v x) : WAction.N z m x = 0 := by
  have hd : WAction.dz F z x = v x := funext (Hyp.Proof.D_z x)
  have he : (m x)⁻¹ *ᵥ v x = vsharp x := by
    rw [← hv, mulVec_mulVec, nonsing_inv_mul _ (isUnit_iff_ne_zero.mpr hm.det_ne), one_mulVec]
  rw [(WAction.Theory.regular (Fintype.card_fin _) (Proof.nice_z x) hm).N_conformal,
    hd, he, Hyp.Proof.v_sq, hz]
  simp

theorem N_g (x : V4 F) : WAction.N z g x = 0 := by
  have hm := Hyp.Proof.isMetric_g x
  by_cases hz : z x = 0
  · exact N_wall hz hm (Hyp.Proof.g_vsharp x)
  · rw [(WAction.Theory.interior (Fintype.card_fin _) (Proof.nice_z x) hm hz).phys_N,
      show WAction.phys z g = (G : V4 F → M4 F) from rfl,
      Hyp.Proof.ricci_G hz, neg_smul, neg_add_cancel, smul_zero]

theorem N_shift {d : F} (hd : 1 + d ≠ 0) (ω : V3 F) (x : V4 F) :
    WAction.N z (shift d ω) x = 0 := by
  by_cases hz : z x = 0
  · refine N_wall hz (metric_shift hd ω x) ?_
    have he : vsharp x = -put 0 (tail x) := by
      funext i
      cases i using Fin.cases <;>
        simp only [vsharp, put_zero, put_succ, Pi.neg_apply, neg_zero]
    rw [← Hyp.Proof.g_vsharp x, he, mulVec_neg, mulVec_neg, shift_tail]
  · have h := (WAction.Theory.covariant (z' := z)
      (Fintype.card_fin _) (nice_screw d ω x) (by rwa [det_screw])
      (nice_const 1) one_ne_zero (Proof.nice_z _) (by rwa [z_screw])
      (.of_forall fun _ => by rw [one_mul, z_screw])
      (Hyp.Proof.isMetric_g _) 0 0 0 (by simp)).T_pull .ric
    rw [pull_eq] at h
    refine h.trans ?_
    change WAction.pull (screw d ω) (fun _ => 1) (fun y => WAction.N z g y) x = 0
    rw [WAction.pull, N_g, mul_zero, zero_mul, smul_zero]

end Collar.Rot
end

namespace Collar

public theorem makeShiftAPI [WAction.Theory] : ShiftAPI where
  cross_mulVec := Rot.cross_mulVec
  rotation_zero := Rot.rotation_zero
  rotation_add := Rot.rotation_add
  rotation_neg := Rot.rotation_neg
  rotation_axis := Rot.rotation_axis
  rotation_orth := Rot.rotation_orth
  det_rotation := Rot.det_rotation
  rotation_zero_axis := Rot.rotation_zero_axis
  rotation_smul := Rot.rotation_smul
  rotation_cross := Rot.rotation_cross
  nice_rotation := Rot.nice_rotation
  dot_rotation := Rot.dot_rotation
  nice_screw := Rot.nice_screw
  jac_screw := Rot.jac_screw
  det_screw := Rot.det_screw
  unscrew_screw := Rot.unscrew_screw
  screw_unscrew := Rot.screw_unscrew
  screw_zero := Rot.screw_zero
  radius_screw := Rot.radius_screw
  z_screw := Rot.z_screw
  screw_pt := Rot.screw_pt
  screw_frame := Rot.screw_frame
  det_wscrew := Rot.det_wscrew
  pull_screw := Rot.pull_screw
  shift_zero := Rot.shift_zero
  det_shift := Rot.det_shift
  vol_shift := Rot.vol_shift
  radial_shift := Rot.radial_shift
  gamma_shift := Rot.gamma_shift
  coef_three_shift := Rot.coef_three_shift
  metric_shift := Rot.metric_shift
  N_shift := Rot.N_shift
  N_g := Rot.N_g

scoped[OAI.MathematicalPhysics.VacuumCollapse.SmoothBranching.Assembly.Main] attribute [instance] SmoothBranching.ADS.Collar.makeShiftAPI

end Collar

end

end OAI.MathematicalPhysics.VacuumCollapse.SmoothBranching.ADS
