module

public import OAI.MathematicalPhysics.VacuumCollapse.SmoothBranching.ADS.Dia.CommonEmptyGeoDiamondAPI
public import OAI.MathematicalPhysics.VacuumCollapse.SmoothBranching.ADS.CommonEmptyGeoRealAPI
public import OAI.MathematicalPhysics.VacuumCollapse.SmoothBranching.ReflectCommonEmptyFrameESU
public import OAI.MathematicalPhysics.VacuumCollapse.SmoothBranching.ADS.WallBoundaryFace

/-!
# Geometry of Poincaré diamonds

Explicit formulas on the cylinder, including the inverse map and
the scaled Jacobian as a Lorentz matrix. We use this to derive formulas
on the disk, including the parity of the collar frame matrix.

All point formulas are exact,
including on the doubled background and through both signs of the
conformal factor.
-/

namespace OAI.MathematicalPhysics.VacuumCollapse.SmoothBranching.ADS.Dia.Proof

set_option autoImplicit false

@[expose] public section
noncomputable section

open SmoothBranching.Extensions
open scoped RealArith

open _root_.Matrix _root_.Set _root_.Filter
open scoped Real Topology _root_.ContDiff Matrix.Norms.Elementwise

/-! ## Recentered sphere coordinates -/

def axisL (b : Bool) : V 4 →ₗ[ℝ] ℝ where
  toFun := axis b
  map_add' := by cases b <;> simp [axis, add_comm]
  map_smul' := by cases b <;> simp [axis]

def sideL (b : Bool) : V 4 →ₗ[ℝ] V 3 where
  toFun := side b
  map_add' _ _ := by cases b <;> funext i <;> fin_cases i <;> rfl
  map_smul' _ _ := by cases b <;> funext i <;> fin_cases i <;> rfl

lemma axis_smul (b : Bool) (r : ℝ) (x : V 4) : axis b (r • x) = r * axis b x :=
  (axisL b).map_smul ..

lemma side_smul (b : Bool) (r : ℝ) (x : V 4) : side b (r • x) = r • side b x :=
  (sideL b).map_smul ..

lemma split_dot (b : Bool) (x y : V 4) :
    x ⬝ᵥ y = side b x ⬝ᵥ side b y + axis b x * axis b y := by
  cases b <;> simp [side, axis, dotProduct, Fin.sum_univ_four, Fin.sum_univ_three]
  exact add_right_comm ..

lemma axis_assemble (b : Bool) (x t) : axis b (assemble b x t) = t := by
  cases b <;> simp [axis, assemble]

lemma side_assemble (b : Bool) (x t) : side b (assemble b x t) = x := by
  cases b <;> funext i <;> fin_cases i <;> rfl

lemma assemble_split (b : Bool) (x : V 4) : assemble b (side b x) (axis b x) = x := by
  cases b <;> funext i <;> fin_cases i <;> first | rfl | exact neg_neg _

lemma sphere_ext {b : Bool} {x y : V 4}
    (h : side b x = side b y) (j : axis b x = axis b y) : x = y := by
  rw [← assemble_split b x, h, j, assemble_split]

lemma spacetime_ext {x y : V 4} (h : x 0 = y 0) (j : sp x = sp y) : x = y := by
  rw [← tx_sp x, h, j, tx_sp]

lemma axis_bound (b : Bool) {x : V 4} (h : x ⬝ᵥ x = 1) : |axis b x| ≤ 1 := by
  rw [split_dot b, ← rad_sq] at h
  apply (sq_le_sq.mp _).trans_eq (abs_one)
  rarith [h, sq_nonneg (rad (side b x))]

lemma side_bound (b : Bool) {x : V 4} (h : x ⬝ᵥ x = 1) : ‖side b x‖ ≤ 1 := by
  rw [split_dot b, ← rad_sq] at h
  apply (norm_le_rad _).trans
  apply le_of_sq_le_sq _ zero_le_one
  rarith [h, sq_nonneg (axis b x)]

lemma val_toSph {n : ℕ} {x : V (n+1)} (hx : x ⬝ᵥ x = 1) :
    (sph.toSph x).1 = x :=
  congrArg Subtype.val (sph.toSph_incl (n := n) ⟨x, hx⟩)

/-! ## Explicit parametrization -/

lemma eta_dot (x y : V 4) : x ⬝ᵥ ESU.eta *ᵥ y = -(x 0 * y 0) + sp x ⬝ᵥ sp y := by
  rw [dotProduct, Fin.sum_univ_succ]
  simp only [ESU.eta, mulVec_diagonal, vecT_zero, vecT_succ, neg_mul, one_mul, mul_neg]
  rfl

lemma quad_eq (X) : 2 * quad X = 1 - X 0 ^ 2 + sp X ⬝ᵥ sp X := by
  rw [quad, eta_dot]
  rarith

def disc (X : V 4) := X 0 ^ 2 + quad X ^ 2

lemma quad_pos {X : V 4} (hx : X 0 = 0) : 0 < quad X := by
  have h := quad_eq X
  rw [hx, ← rad_sq] at h
  rarith [h, sq_nonneg (rad (sp X))]

lemma disc_pos (X) : 0 < disc X := by
  unfold disc
  by_cases hx : X 0 = 0
  · exact add_pos_of_nonneg_of_pos (sq_nonneg _) (pow_pos (quad_pos hx) _)
  · exact add_pos_of_pos_of_nonneg (sq_pos_of_ne_zero hx) (sq_nonneg _)

lemma factor_pos (X) : 0 < factor X :=
  inv_pos.mpr (Real.sqrt_pos_of_pos (disc_pos X))

lemma factor_sq (X) : (factor X)⁻¹ ^ 2 = disc X := by
  rw [factor, inv_inv]
  exact Real.sq_sqrt (disc_pos X).le

lemma denom_pos (X) : 0 < (factor X)⁻¹ + quad X := by
  have hi := inv_pos.mpr (factor_pos X)
  by_cases h : X 0 = 0
  · exact add_pos hi (quad_pos h)
  · rw [← neg_lt_iff_pos_add]
    apply lt_of_pow_lt_pow_left₀ 2 hi.le
    rw [factor_sq, disc, neg_sq]
    exact lt_add_of_pos_left _ (sq_pos_of_ne_zero h)

lemma embed_val (b) (X) :
    (embed b X).2.1 = factor X • assemble b (sp X) (1 - quad X) := by
  refine val_toSph ?_
  rw [smul_dotProduct, dotProduct_smul, split_dot b, side_assemble,
    axis_assemble, smul_eq_mul, smul_eq_mul]
  have : sp X ⬝ᵥ sp X + (1 - quad X) * (1 - quad X) = disc X := by
    unfold disc
    rarith [quad_eq X]
  rw [this, ← factor_sq]
  field_simp [(factor_pos X).ne']

lemma stamp_mem (X) : |stamp X| < π := by
  unfold stamp
  generalize X 0 / ((factor X)⁻¹ + quad X) = t
  exact abs_lt.mpr ⟨by rarith [Real.neg_pi_div_two_lt_arctan t],
    by rarith [Real.arctan_lt_pi_div_two t]⟩

lemma stamp_trig (X) :
    Real.sin (stamp X) = factor X * X 0 ∧ Real.cos (stamp X) = factor X * quad X := by
  have hd := denom_pos X
  have hr := inv_pos.mpr (factor_pos X)
  have hs := factor_sq X
  unfold disc at hs
  rw [stamp]
  set r := (factor X)⁻¹
  rw [show factor X = r⁻¹ from (inv_inv _).symm]
  set t := X 0 / (r + quad X)
  have h : 1 + t ^ 2 = 2 * r / (r + quad X) := by
    unfold t; field_simp; rarith [hs]
  rw [Real.sin_two_mul, Real.cos_two_mul, Real.sin_arctan, Real.cos_arctan, div_pow (1 : ℝ),
    mul_assoc, div_mul_div_comm, ← sq, Real.sq_sqrt (by positivity), h]
  constructor
  · unfold t
    field_simp
  · field_simp; rarith

lemma sin_stamp (X) : Real.sin (stamp X) = factor X * X 0 := (stamp_trig X).1
lemma cos_stamp (X) : Real.cos (stamp X) = factor X * quad X := (stamp_trig X).2

lemma embed_time (b X) : (embed b X).1 = stamp X := rfl

lemma z_embed (X) : ESU.z (embed true X) = factor X * X 3 := by
  rw [ESU.z, S3.z, embed_val]
  rfl

lemma scale_embed (b X) : scale b (embed b X) = factor X := by
  rw [scale, embed_val, axis_smul, axis_assemble, embed_time, cos_stamp]
  rarith

lemma numer_vec (b p) : numer b p = tx (Real.sin p.1) (side b p.2.1) :=
  spacetime_ext rfl ((space_vecT ..).trans (sp_tx ..).symm)

lemma sp_smul' (r : ℝ) (x : V 4) : sp (r • x) = r • sp x := rfl

lemma numer_embed (b X) : numer b (embed b X) = factor X • X := by
  rw [numer_vec, embed_val, side_smul, side_assemble, embed_time, sin_stamp]
  exact spacetime_ext rfl (sp_tx ..)

lemma coord_embed (b X) : coord b (embed b X) = X := by
  rw [coord, scale_embed, numer_embed, inv_smul_smul₀ (factor_pos X).ne']

section
variable {b : Bool} {p : ESU}

lemma scale_coord (hp : scale b p ≠ 0) :
    scale b p • coord b p = numer b p := smul_inv_smul₀ hp _

lemma time_coord (hp : scale b p ≠ 0) :
    scale b p * coord b p 0 = Real.sin p.1 := congrFun (scale_coord hp) 0

lemma space_coord (hp : scale b p ≠ 0) :
    scale b p • sp (coord b p) = side b p.2.1 := by
  rw [← sp_smul', scale_coord hp, numer_vec, sp_tx]

lemma quad_coord (hp : scale b p ≠ 0) :
    scale b p * quad (coord b p) = Real.cos p.1 := by
  have h := p.2.2
  rw [split_dot b, ← space_coord hp, smul_dotProduct, dotProduct_smul,
    smul_eq_mul, smul_eq_mul] at h
  have s := Real.sin_sq_add_cos_sq p.1
  rw [← time_coord hp] at s
  have q := congrArg (fun r => scale b p ^ 2 * r) (quad_eq (coord b p))
  apply mul_right_inj' hp |>.mp
  unfold scale at *
  rarith [h,s,q]

lemma factor_coord (hp : scale b p ≠ 0) :
    factor (coord b p) = |scale b p| := by
  apply (sq_eq_sq₀ (factor_pos _).le (abs_nonneg _)).mp
  rw [sq_abs, ← inv_inv (factor _), inv_pow, factor_sq]
  apply inv_eq_of_mul_eq_one_left
  rw [disc, mul_add, ← mul_pow, ← mul_pow, time_coord hp, quad_coord hp,
    Real.sin_sq_add_cos_sq]

lemma principal (hp : 0 < scale b p) :
    ∃ k : ℤ, p = ESU.shift (k * (2*π)) (embed b (coord b p)) := by
  have hf := (factor_coord hp.ne').trans (abs_of_pos hp)
  have hc : Real.cos (stamp (coord b p) - p.1) = 1 := by
    rw [Real.cos_sub, sin_stamp, cos_stamp, hf, time_coord hp.ne',
      quad_coord hp.ne', ← sq, ← sq, add_comm, Real.sin_sq_add_cos_sq]
  obtain ⟨k, hk⟩ := (Real.cos_eq_one_iff _).mp hc
  refine ⟨-k, Prod.ext ?_ (Subtype.ext ?_)⟩
  · change p.1 = stamp (coord b p) + _
    rw [Int.cast_neg]
    rarith [hk]
  · change p.2.1 = (embed b (coord b p)).2.1
    rw [embed_val, hf]
    apply sphere_ext (b := b)
    · rw [side_smul, side_assemble, space_coord hp.ne']
    · rw [axis_smul, axis_assemble, mul_sub, mul_one, quad_coord hp.ne', scale]
      rarith

lemma embed_coord (hp : 0 < scale b p) (ht : |p.1| ≤ π) :
    embed b (coord b p) = p := by
  obtain ⟨k,hk⟩ := principal hp
  refine Prod.ext ?_ (congrArg Prod.snd hk).symm
  rw [embed_time, ← sub_eq_zero]
  have hr := abs_lt.mp (stamp_mem (coord b p))
  have ht' := abs_le.mp ht
  apply (Real.cos_eq_one_iff_of_lt_of_lt (by rarith [hr.1, ht'.2]) (by rarith [hr.2, ht'.1])).mp
  have hx : p.1 = stamp (coord b p) + k * (2 * π) := congrArg Prod.fst hk
  rw [hx, sub_add_cancel_left, Real.cos_neg]
  exact (Real.cos_eq_one_iff _).mpr ⟨k,rfl⟩

end

/-! ## Bounds -/

lemma scale_bound (b p) : scale b p ≤ 2 :=
  (add_le_add (Real.cos_le_one _) (abs_le.mp (axis_bound b p.2.2)).2).trans_eq (by norm_num)

lemma numer_bound (b p) : ‖numer b p‖ ≤ 1 := by
  rw [numer_vec, norm_tx]
  exact max_le (Real.abs_sin_le_one _) (side_bound b p.2.2)

lemma factor_le (X) : factor X * (1 + ‖X‖) ≤ 4 := by
  have h := numer_bound true (embed true X)
  rw [numer_embed, norm_smul, Real.norm_of_nonneg (factor_pos X).le] at h
  have g := scale_bound true (embed true X)
  rw [scale_embed] at g
  rarith [h, g]

lemma inv_factor_le (X) : (factor X)⁻¹ ≤ 10 * (1 + ‖X‖)^2 := by
  calc
    _ ≤ |X 0| + |quad X| := by
      apply le_of_sq_le_sq _ (by positivity)
      rw [factor_sq, disc, add_sq, sq_abs, sq_abs]
      gcongr
      exact le_add_of_nonneg_right (by positivity)
    _ ≤ _ := by
      have hx : |X 0| ≤ ‖X‖ := norm_le_pi_norm X _
      have hx2 := sq_le_sq.mpr (hx.trans (le_abs_self _))
      have hs : rad (sp X) ≤ 2 * ‖X‖ := by
        apply (rad_le _).trans
        gcongr
        · apply Real.sqrt_le_iff.mpr
          norm_num
        · exact norm_sp_le X
      have hs2 := pow_le_pow_left₀ (rad_nonneg _) hs 2
      have hq := quad_eq X
      rw [← rad_sq] at hq
      rw [← le_sub_iff_add_le', abs_le]
      constructor <;>
        rarith [hx, hx2, hs2, hq, norm_nonneg X, sq_nonneg (X 0), sq_nonneg (rad (sp X))]

/-! ## A Lorentz matrix from the cone -/

def leg (i : Fin 4) : V 4 := Pi.single i 1

def dt (i) := leg i 0
def dq (p : ESU) (i) := S3.basisAt p.2 (sp (leg i))

lemma dq_zero (p) : dq p 0 = 0 := by
  have : sp (leg 0) = 0 := funext fun i => by simp [sp, leg]
  rw [dq, this, ← S3.basis_mulVec, mulVec_zero]

lemma dq_succ (p) (i : Fin 3) : dq p i.succ = S3.basisAt p.2 (Pi.single i 1) := by
  have : sp (leg i.succ) = Pi.single i 1 := by
    funext j
    simp [sp, leg, Pi.single_apply]
  rw [dq, this]

lemma grad_eq (b p i) :
    gradScale b p i = -Real.sin p.1 * dt i + axis b (dq p i) := by
  cases i using Fin.cases
  · rw [dq_zero, show axis b 0 = _ from map_zero (axisL b)]
    simp [gradScale, dt, leg]
  · rw [dq_succ]
    simp [gradScale, vecT_succ, dt, leg, Ne.symm (Fin.succ_ne_zero _)]

lemma jacNum_col (b p i) :
    (jacNum b p).col i = tx (Real.cos p.1 * dt i) (side b (dq p i)) := by
  have h0 : side b 0 = 0 := map_zero (sideL b)
  funext j
  cases i using Fin.cases <;> cases j using Fin.cases <;>
    simp [jacNum, Collar.block_succ, Collar.put_succ, dq_zero, h0, dt, leg,
      dq_succ, Ne.symm (Fin.succ_ne_zero _)]

lemma lor_col (b p i) :
    (lor b p).col i = (jacNum b p).col i - gradScale b p i • coord b p := by
  funext j
  rw [lor, col_apply, Matrix.sub_apply, vecMulVec_apply, mul_comm]
  rfl

/-- Adjust a tangent on the cone by a multiple of the radius, so
its scale derivative vanishes. This gives a representative of the
same Lorentz length, and complementary coordinates cancel out. -/
lemma lor_adjust {b p} (hp : scale b p ≠ 0) (i) :
    ∃ r : ℝ,
      (lor b p).col i 0 = Real.cos p.1 * dt i + r * Real.sin p.1 ∧
      sp ((lor b p).col i) = side b (dq p i + r • p.2.1) ∧
      axis b (dq p i + r • p.2.1) =
        Real.sin p.1 * dt i - r * Real.cos p.1 := by
  refine ⟨-(gradScale b p i * (scale b p)⁻¹), ?_⟩
  rw [lor_col, jacNum_col, coord, smul_smul, numer_vec]
  constructor
  · rw [Pi.sub_apply, Pi.smul_apply, tx_zero, tx_zero, neg_mul, smul_eq_mul]
    rfl
  constructor
  · rw [sp_sub, sp_smul', sp_tx, sp_tx,
      show side b = ⇑(sideL b) from rfl,
      map_add, map_smul, neg_smul, sub_eq_add_neg]
  · rw [show axis b (_ + _) = _ from map_add (axisL b) _ _]
    change axis b _ + axis b _ = _
    rw [axis_smul]
    field_simp
    rw [grad_eq, scale]
    rarith

lemma lor_orth {b p} (hp : scale b p ≠ 0) :
    (lor b p)ᵀ * ESU.eta * lor b p = ESU.eta := by
  ext i j
  rw [mul_assoc, Matrix.mul_apply]
  have hl : leg i ⬝ᵥ ESU.eta *ᵥ leg j = ESU.eta i j := by simp [leg]
  change (lor b p).col i ⬝ᵥ ESU.eta *ᵥ (lor b p).col j = _
  obtain ⟨r, t, x, a⟩ := lor_adjust hp i
  obtain ⟨s, u, y, c⟩ := lor_adjust hp j
  rw [← hl, eta_dot, eta_dot, t, u, x, y,
    eq_sub_of_add_eq (split_dot b _ _).symm, a, c,
    add_dotProduct, dotProduct_add, dotProduct_add, dotProduct_smul,
    smul_dotProduct, smul_dotProduct, dotProduct_smul,
    dq, dq, S3.basis_dot, S3.dot_basis, dotProduct_comm (S3.basisAt _ _),
    S3.dot_basis, p.2.2]
  unfold dt
  simp only [smul_eq_mul, mul_zero, add_zero, zero_add, mul_one]
  linear_combination - (leg i 0 * leg j 0 + r * s) * Real.sin_sq_add_cos_sq p.1

lemma eta_mul_eta : ESU.eta * ESU.eta = 1 := by
  rw [ESU.eta, diagonal_mul_diagonal, ← diagonal_one]
  congr 1
  funext i
  cases i using Fin.cases <;> simp [vecT_succ]

lemma lorInv_lor {b p} (hp : scale b p ≠ 0) :
    lorInv b p * lor b p = 1 := by
  rw [lorInv, mul_assoc ESU.eta, mul_assoc, lor_orth hp, eta_mul_eta]

lemma lor_lorInv {b p} (hp : scale b p ≠ 0) :
    lor b p * lorInv b p = 1 := mul_eq_one_comm.mp (lorInv_lor hp)

lemma time_lor {b p} (hp : 0 < scale b p) : 0 < lor b p 0 0 := by
  rw [lor, Matrix.sub_apply, vecMulVec_apply]
  change 0 < Real.cos p.1 - coord b p 0 * -Real.sin p.1
  have h : scale b p / 2 ≤ Real.cos p.1 - coord b p 0 * -Real.sin p.1 := by
    apply le_of_mul_le_mul_left _ hp
    rw [mul_sub, ← mul_assoc, time_coord hp.ne', scale]
    have h := sq_le_sq.mpr ((axis_bound b p.2.2).trans (le_abs_self _))
    rarith [h, Real.sin_sq_add_cos_sq p.1, sq_nonneg (Real.sin p.1)]
  exact (half_pos hp).trans_le h

lemma basis_dot_one (p : ESU) (j) :
    S3.basisAt p.2 (Pi.single j 1) ⬝ᵥ S3.basisAt p.2 (Pi.single j 1) = 1 := by
  rw [S3.basis_dot]; simp

lemma jac_bound (b p i j) : ‖jacNum b p i j‖ ≤ 1 := by
  cases i using Fin.cases <;> cases j using Fin.cases
  · exact Real.abs_cos_le_one _
  · simp [jacNum, Collar.put_succ]
  · simp [jacNum, Collar.block_succ]
  · simp only [jacNum, Collar.block_succ, Collar.put_succ, of_apply]
    exact (norm_le_pi_norm _ _).trans (side_bound b (basis_dot_one ..))

lemma grad_bound (b p i) : ‖gradScale b p i‖ ≤ 1 := by
  cases i using Fin.cases
  · rw [gradScale, vecT_zero, norm_neg]
    exact Real.abs_sin_le_one _
  · rw [gradScale, vecT_succ]
    exact axis_bound b (basis_dot_one ..)

lemma lor_bound (b p) : ‖lor b p‖ ≤ 1 + ‖coord b p‖ := by
  refine (Matrix.norm_le_iff (by positivity)).mpr fun i j => ?_
  rw [lor, Matrix.sub_apply, vecMulVec_apply]
  apply (norm_sub_le ..).trans
  rw [norm_mul]
  refine add_le_add (jac_bound ..) ?_
  exact (mul_le_of_le_one_right (norm_nonneg _) (grad_bound ..)).trans (norm_le_pi_norm _ _)

/-! ## Smoothness -/

lemma contDiff_quad : ContDiff ℝ ∞ quad := by
  have he : quad = fun X => (1 - X 0 ^ 2 + sp X ⬝ᵥ sp X) / 2 := by
    funext X
    rarith [quad_eq X]
  rw [he]
  exact ((contDiff_const.sub ((contDiff_apply ℝ ℝ _).pow 2)).add
    (contDiff_sp.dotProduct contDiff_sp)).div_const _

lemma contDiff_factor : ContDiff ℝ ∞ factor :=
  ((((contDiff_apply ℝ ℝ _).pow 2).add (contDiff_quad.pow 2)).sqrt
    (fun X => (disc_pos X).ne')).inv (fun X => (Real.sqrt_pos_of_pos (disc_pos X)).ne')

lemma contDiff_stamp : ContDiff ℝ ∞ stamp :=
  contDiff_const.mul (Real.contDiff_arctan.comp
    ((contDiff_apply ℝ ℝ _).div
      ((contDiff_factor.inv (fun _ => (factor_pos _).ne')).add contDiff_quad)
      (fun X => (denom_pos X).ne')))

def assembleL (b : Bool) : V 3 × ℝ →ₗ[ℝ] V 4 where
  toFun x := assemble b x.1 x.2
  map_add' _ _ := by
    cases b <;> funext i <;> fin_cases i <;> first | rfl | exact neg_add _ _
  map_smul' _ _ := by
    cases b <;> funext i <;> fin_cases i <;> first | rfl | exact (mul_neg _ _).symm

lemma cd_embed (b) : Cd (flat 4) ESU ∞ (embed b) := by
  have h : ContDiff ℝ ∞ (ESU.incl ∘ embed b) := by
    have he : ESU.incl ∘ embed b = fun X =>
        (stamp X, factor X • assemble b (sp X) (1 - quad X)) :=
      funext fun X => Prod.ext rfl (embed_val b X)
    rw [he]
    exact contDiff_stamp.prodMk (contDiff_factor.smul
      ((assembleL b).toContinuousLinearMap.contDiff.comp
        (contDiff_sp.prodMk (contDiff_const.sub contDiff_quad))))
  exact fun _ => ESU.cdAt_iff_cm_incl.mpr (cmAt_flat_iff.mpr h.contDiffAt)

lemma cm_scale (b) : Cm ESU ∞ (scale b) :=
  (ESU.cm_incl.fst.postcomp Real.contDiff_cos).add
    (ESU.cm_incl.snd.postcomp (axisL b).toContinuousLinearMap.contDiff)

lemma cm_numer (b) : Cm ESU ∞ (numer b) := by
  rw [funext (numer_vec b)]
  exact ((ESU.cm_incl.fst.postcomp Real.contDiff_sin).prodMk
    (ESU.cm_incl.snd.postcomp (sideL b).toContinuousLinearMap.contDiff)).postcomp
    (txCLE 3).contDiff

lemma cm_dq (i) : Cm ESU ∞ (fun p => dq p i) :=
  (S3.cm_basisAt _).comp (cd_snd S3.reg)

lemma cm_gradScale (b) : Cm ESU ∞ (gradScale b) := by
  refine cm_pi.mpr fun i => ?_
  simp only [grad_eq]
  exact ((ESU.cm_incl.fst.postcomp Real.contDiff_sin).neg.mul cm_const).add
    ((cm_dq i).postcomp (axisL b).toContinuousLinearMap.contDiff)

lemma cm_jacNum (b) : Cm ESU ∞ (jacNum b) := by
  have h i : Cm ESU ∞ (fun p => (jacNum b p).col i) := by
    simp only [jacNum_col]
    exact (((ESU.cm_incl.fst.postcomp Real.contDiff_cos).mul cm_const).prodMk
      ((cm_dq i).postcomp (sideL b).toContinuousLinearMap.contDiff)).postcomp
      (txCLE 3).contDiff
  exact cm_matrix.mpr fun i j => (h j).apply i

lemma cmAt_coord {b p} (hp : scale b p ≠ 0) : CmAt ESU ∞ (coord b) p :=
  ((cm_scale b).cmAt.inv hp).smul (cm_numer b).cmAt

lemma cmAt_lor {b p} (hp : scale b p ≠ 0) : CmAt ESU ∞ (lor b) p :=
  (cm_jacNum b).cmAt.sub (cmAt_matrix.mpr fun i j =>
    ((cmAt_coord hp).apply i).mul ((cm_gradScale b).cmAt.apply j))

/-! ## Jacobians -/

lemma E_comb {E F : Type} [NormedAddCommGroup E] [NormedSpace ℝ E]
    [NormedAddCommGroup F] [NormedSpace ℝ F]
    (p : ESU) (i) (f : ℝ → ℝ) (hf : ContDiff ℝ 1 f)
    (L : V 4 →ₗ[ℝ] E) (K : ℝ × E →L[ℝ] F) :
    Ederiv i (fun q => K (f q.1, L q.2.1)) p =
      K (deriv f p.1 * dt i, L (dq p i)) := by
  have h : (frD ESU ESU.frame i (fun q => (ESU.incl q).1) p,
      frD ESU ESU.frame i (fun q => (ESU.incl q).2) p) =
      (dt i, dq p i) :=
    (frD_prodMk _ ESU.cm_incl.fst.cmAt ESU.cm_incl.snd.cmAt i).symm.trans (Ederiv_incl p i)
  have ht := (ESU.cm_incl.fst.postcomp hf).cmAt (x := p)
  have hx := (ESU.cm_incl.snd.postcomp (L.toContinuousLinearMap.contDiff (n := 1))).cmAt (x := p)
  refine (frD_clm _ (ht.prodMk hx) K i).trans (congrArg _ ((frD_prodMk _ ht hx i).trans ?_))
  rcases Prod.mk.inj h with ⟨ht,hx⟩
  apply Prod.ext
  · refine (frD_postcomp _ ESU.cm_incl.fst.cmAt
      (hf.differentiable one_ne_zero _) i).trans ?_
    rw [ht, fderiv_eq_smul_deriv]
    exact mul_comm ..
  · refine (frD_clm _ ESU.cm_incl.snd.cmAt L.toContinuousLinearMap i).trans ?_
    rw [hx]
    rfl

lemma E_scale (b p i) : Ederiv i (scale b) p = gradScale b p i := by
  rw [grad_eq]
  refine (E_comb p i _ Real.contDiff_cos (axisL b)
    (ContinuousLinearMap.fst ℝ ℝ ℝ + ContinuousLinearMap.snd ℝ ℝ ℝ)).trans ?_
  rw [Real.deriv_cos]
  rfl

lemma E_numer (b p i) : Ederiv i (numer b) p = (jacNum b p).col i := by
  rw [funext (numer_vec b), jacNum_col]
  refine (E_comb p i _ Real.contDiff_sin (sideL b)
    (txCLE 3).toContinuousLinearMap).trans ?_
  rw [Real.deriv_sin]
  rfl

lemma E_coord {b p} (hp : scale b p ≠ 0) (i) :
    Ederiv i (coord b) p = (scale b p)⁻¹ • (lor b p).col i := by
  have he : (fun q => scale b q • coord b q) =ᶠ[𝓝 p] numer b :=
    ((cm_scale b).cmAt.continuousAt.eventually_ne hp).mono fun _ => scale_coord
  have he' := frD_congr ESU.frame i he
  rw [frD_smul _ ((cm_scale b).cmAt.of_le (by decide))
      ((cmAt_coord hp).of_le (by decide)),
    ← Ederiv, ← Ederiv, ← Ederiv, E_numer, E_scale] at he'
  rw [lor_col, ← he']
  rw [add_sub_cancel_left, inv_smul_smul₀ hp]

lemma jac_coord {b p} (hp : scale b p ≠ 0) :
    jac ESU (flat 4) (coord b) p = (scale b p)⁻¹ • (lor b p * ESU.coframe p) := by
  have h : jac ESU (flat 4) (coord b) p * ESU.frame p =
      (scale b p)⁻¹ • lor b p := by
    ext i j
    have d := E_coord hp j
    rw [Ederiv, frD, ← jac_mulVec_flat] at d
    exact congrFun d i
  rw [← Matrix.smul_mul, ← h, mul_assoc, ESU.frame_mul_coframe, mul_one]

lemma jac_embed (b X) :
    ESU.coframe (embed b X) * jac (flat 4) ESU (embed b) X =
      factor X • lorInv b (embed b X) := by
  have hp : scale b (embed b X) ≠ 0 := scale_embed b X ▸ (factor_pos X).ne'
  have h := jac_comp (M := flat 4) (f := embed b) X
    (((cmAt_coord hp).cdAt (flat 4)).of_le (show 1 ≤ ∞ by decide))
    (((cd_embed b) X).of_le (show 1 ≤ ∞ by decide))
  rw [show coord b ∘ embed b = id from funext (coord_embed b), jac_id,
    jac_coord hp, scale_embed, Matrix.smul_mul, mul_assoc] at h
  rw [← mul_one (lorInv _ _), h, Matrix.mul_smul, ← mul_assoc (lorInv _ _),
    lorInv_lor hp, one_mul, smul_inv_smul₀ (factor_pos X).ne']

/-! ## Symmetries -/

lemma axis_neg (b q) : axis b (-q) = -axis b q := (axisL b).map_neg _
lemma side_neg (b q) : side b (-q) = -side b q := (sideL b).map_neg _

lemma scale_antipode (b p) : scale b (antipode p) = -scale b p := by
  change Real.cos (p.1 + π) + axis b (-p.2.1) = _
  rw [scale, Real.cos_add_pi, axis_neg, neg_add]

lemma numer_antipode (b p) : numer b (antipode p) = -numer b p := by
  rw [numer_vec, numer_vec]
  change tx (Real.sin (p.1 + π)) (side b (-p.2.1)) = _
  rw [Real.sin_add_pi, side_neg, tx_neg]

lemma coord_antipode (b p) : coord b (antipode p) = coord b p := by
  rw [coord, coord, scale_antipode, numer_antipode, inv_neg, neg_smul_neg]

lemma dq_antipode (p i) : dq (antipode p) i = -dq p i :=
  (mulQL _).map_neg _

lemma grad_antipode (b p) : gradScale b (antipode p) = -gradScale b p := by
  funext i
  rw [grad_eq, Pi.neg_apply, grad_eq, dq_antipode, axis_neg, antipode]
  simp
  exact add_comm ..

lemma jac_antipode (b p) : jacNum b (antipode p) = -jacNum b p := by
  ext i j
  change (jacNum b (antipode p)).col j i = -(jacNum b p).col j i
  rw [jacNum_col, jacNum_col, dq_antipode, side_neg, antipode]
  simp [tx_neg]

lemma lor_antipode (b p) : lor b (antipode p) = -lor b p := by
  rw [lor, lor, jac_antipode, coord_antipode, grad_antipode, vecMulVec_neg]
  abel

lemma scale_mirror (p) : scale true (ESU.mirror p) = scale true p :=
  congrArg (fun v : V 3 => Real.cos p.1 + -v 2) (S3.xyz_mirror p.2)

lemma numer_mirror (p) :
    numer true (ESU.mirror p) = mirror *ᵥ numer true p := by
  funext i
  rw [mirror, mulVec_diagonal]
  fin_cases i
  · exact (one_mul (Real.sin p.1)).symm
  · exact (congrFun (S3.xyz_mirror p.2) 0).trans (one_mul _).symm
  · exact (congrFun (S3.xyz_mirror p.2) 1).trans (one_mul _).symm
  · exact (S3.z_mirror p.2).trans (neg_one_mul _).symm

lemma coord_mirror (p) : coord true (ESU.mirror p) = mirror *ᵥ coord true p := by
  rw [coord, coord, scale_mirror, numer_mirror, mulVec_smul]

/-! ## Orientation -/

lemma lor_periodic (b p) (k : ℤ) :
    lor b (ESU.shift (k * (2*π)) p) = lor b p := by
  simp only [lor, jacNum, gradScale, coord, scale, numer, ESU.shift,
    Real.sin_add_int_mul_two_pi, Real.cos_add_int_mul_two_pi]

def origin : ESU := (0,1)

lemma scale_origin_pos (b) : 0 < scale b origin := by
  cases b
  · change 0 < Real.cos 0 + 1
    norm_num
  · change 0 < Real.cos 0 + -0
    norm_num

lemma lor_origin (b) : lor b origin = 1 := by
  have hd (v) : S3.basisAt origin.2 v = packQ v 0 := mulQ_one _
  have ho : origin.2.1 = packQ 0 1 := rfl
  have ht : origin.1 = (0 : ℝ) := rfl
  have h i : (lor b origin).col i = leg i := by
    rw [lor_col, jacNum_col, grad_eq, coord, scale, numer_vec,
      dq, hd, ht, ho, Real.cos_zero, Real.sin_zero, one_mul]
    apply spacetime_ext
    · simp [dt]
    rw [sp_sub, sp_smul', sp_smul', sp_tx, sp_tx]
    generalize sp (leg i) = v
    cases b <;> apply ext3 <;> simp [side, axis, packQ]
  ext i j
  exact (congrFun (h j) i).trans (by simp [leg, Pi.single_apply, Matrix.one_apply])

lemma scale_embed_ne (b X) : scale b (embed b X) ≠ 0 := by
  rw [scale_embed]
  exact (factor_pos X).ne'

lemma det_lor_sq {b p} (hp : scale b p ≠ 0) : (lor b p).det ^ 2 = 1 := by
  have h := congrArg Matrix.det (lorInv_lor hp)
  have e := congrArg Matrix.det eta_mul_eta
  rw [det_mul, lorInv, det_mul, det_mul, det_transpose, det_one] at h
  rw [det_mul, det_one] at e
  linear_combination h - (lor b p).det ^ 2 * e

lemma det_lor_principal {b p} (hp : 0 < scale b p) : (lor b p).det = 1 := by
  let f (X) := (lor b (embed b X)).det
  have cf : Continuous f := continuous_iff_continuousAt.mpr fun X =>
    ContinuousAt.matrix_det ((cmAt_lor (scale_embed_ne b X)).continuousAt.comp
      ((cd_embed b) X).continuousAt)
  have eq (p) (hp : 0 < scale b p) : (lor b p).det = f (coord b p) := by
    obtain ⟨k, hk⟩ := principal hp
    conv_lhs => rw [hk, lor_periodic]
  apply (sq_eq_sq₀ _ zero_le_one).mp (by rw [det_lor_sq hp.ne', one_pow])
  by_contra! h
  obtain ⟨X,hX⟩ := intermediate_value_univ (coord b p) (coord b origin) cf
    (show (0:ℝ) ∈ Icc _ _ from
      ⟨by rw [← eq p hp]; exact h.le,
       by rw [← eq origin (scale_origin_pos _), lor_origin, det_one]; norm_num⟩)
  have h' : f X ^ 2 = 1 := det_lor_sq (scale_embed_ne b X)
  simp [hX] at h'

lemma det_lor {b p} (hp : scale b p ≠ 0) : (lor b p).det = 1 := by
  rcases lt_or_gt_of_ne hp with h|h
  · have hs : 0 < scale b (antipode p) := by rw [scale_antipode]; exact neg_pos.mpr h
    have hr := det_lor_principal hs
    rw [lor_antipode, det_neg] at hr
    norm_num at hr
    exact hr
  · exact det_lor_principal h

/-! ## Horizons -/

lemma countable_cos (c : ℝ) : Set.Countable {t | Real.cos t = c} := by
  rcases Set.eq_empty_or_nonempty {t | Real.cos t = c} with h | ⟨t,ht⟩
  · rw [h]; exact countable_empty
  · refine ((countable_range (fun k : ℤ => 2 * k * π + t)).union
      (countable_range (fun k : ℤ => 2 * k * π - t))).mono ?_
    intro y hy
    obtain ⟨k, h|h⟩ := Real.cos_eq_cos_iff.mp ((show Real.cos t = c from ht).trans
      (show Real.cos y = c from hy).symm)
    · exact .inl ⟨k,h.symm⟩
    · exact .inr ⟨k,h.symm⟩

open MeasureTheory in
lemma horizon {α : Type} [TopologicalSpace α] (s : Set α) (c : ℝ) {f : ℝ → α}
    (hf : Continuous f) (h : ∀ u, Real.cos u ≠ c → f u ∈ s) (t : ℝ) :
    f t ∈ closure s := by
  have hd : Dense {u | Real.cos u ≠ c} := Measure.dense_of_ae (μ := volume)
    (ae_iff.mpr (by simpa using (countable_cos c).measure_zero volume))
  exact closure_mono (image_subset_iff.mpr h) (mem_closure_image hf.continuousAt (hd t))

lemma dense (b) : Dense {p | scale b p ≠ 0} := by
  rintro ⟨t,q⟩
  refine horizon _ (-axis b q.1) (f := fun x => (x,q)) (by fun_prop) ?_ t
  intro u hu
  exact mt eq_neg_of_add_eq_zero_left hu

lemma ddense : Dense {x | dscale x ≠ 0} := by
  intro x
  rw [← tx_sp x]
  refine horizon _ (sph.factor (sp x) * x 3) (f := fun t => tx t (sp x)) ?_ ?_ _
  · exact (contDiff_id.tx (contDiff_const (n := 1))).continuous
  · intro u hu
    change dscale _ ≠ 0
    rw [dscale, sp_tx, tx_zero]
    exact sub_ne_zero.mpr hu

lemma wallDense : Dense {p | wallScale p ≠ 0} := by
  rintro ⟨t,w⟩
  refine horizon _ (sph.factor w.1 * w.1 2) (f := fun x => (x,w)) (by fun_prop) ?_ t
  intro u hu
  change wallScale _ ≠ 0
  rw [wallScale, cylMap, dscale, sp_tx, tx_zero]
  exact sub_ne_zero.mpr hu

/-! ## Disk -/

lemma time_unstereo (x) : (ESU.stereo.symm x).1 = x 0 := by rw [ESU.stereo_symm]

lemma valid_of_nonneg {X : V 4} (hx : 0 ≤ X 3) : valid X :=
  (add_pos_of_pos_of_nonneg zero_lt_one (mul_nonneg (factor_pos X).le hx)).ne'

lemma isOpen_valid : IsOpen {X | valid X} :=
  isOpen_ne_fun (continuous_const.add (contDiff_factor.continuous.mul
    (continuous_apply _))) continuous_const

lemma dembed_time (X) : dembed X 0 = stamp X := by
  rw [dembed, ESU.stereo_apply, vecT_zero, embed_time]

lemma stereo_valid {X} (hx : valid X) : embed true X ∈ ESU.stereo.source := by
  rwa [ESU.mem_stereo, z_embed]

lemma stereo_dembed {X} (hx : valid X) :
    ESU.stereo.symm (dembed X) = embed true X := ESU.stereo.left_inv (stereo_valid hx)

lemma dcoord_last {x} (hx : dscale x ≠ 0) :
    dscale x * dcoord x 3 = defZ x := by
  rw [dcoord, Pi.smul_apply, smul_eq_mul, mul_inv_cancel_left₀ hx]
  rfl

lemma contDiffAt_dembed {X} (hx : valid X) : ContDiffAt ℝ ∞ dembed X :=
  cdAt_flat_iff.mp ((ESU.isChart_stereo.cdAt (stereo_valid hx)).comp (M := flat 4)
    (f := embed true) X (cd_embed true X))

section
variable [Hyp.RealAPI]

lemma scale_stereo (x) : scale true (ESU.stereo.symm x) = dscale x := by
  rw [scale, time_unstereo, Hyp.val_unstereo]
  rfl

lemma numer_stereo (x) : numer true (ESU.stereo.symm x) = dnumer x := by
  rw [numer, time_unstereo, Hyp.val_unstereo]
  funext i
  fin_cases i <;> rfl

lemma z_stereo (x) : ESU.z (ESU.stereo.symm x) = defZ x := by
  rw [ESU.z, S3.z, Hyp.val_unstereo]
  rfl

lemma coord_stereo (x) : coord true (ESU.stereo.symm x) = dcoord x := by
  rw [coord, dcoord, scale_stereo, numer_stereo]

lemma scale_stereo_ne {x} (hx : dscale x ≠ 0) :
    scale true (ESU.stereo.symm x) ≠ 0 := by rwa [scale_stereo]

lemma dcoord_dembed {X} (hx : valid X) : dcoord (dembed X) = X := by
  rw [← coord_stereo, stereo_dembed hx, coord_embed]

lemma dscale_dembed {X} (hx : valid X) : dscale (dembed X) = factor X := by
  rw [← scale_stereo, stereo_dembed hx, scale_embed]

lemma defZ_dembed {X} (hx : valid X) : defZ (dembed X) = factor X * X 3 := by
  rw [← z_stereo, stereo_dembed hx, z_embed]

lemma factor_dcoord {x} (hx : dscale x ≠ 0) : factor (dcoord x) = |dscale x| := by
  rw [← coord_stereo, factor_coord (scale_stereo_ne hx), scale_stereo]

lemma valid_dcoord {x} (hx : 0 < dscale x) : valid (dcoord x) := by
  rw [valid, factor_dcoord hx.ne', abs_of_pos hx, dcoord_last hx.ne',
    defZ, add_sub_cancel]
  exact (sph.factor_pos _).ne'

lemma dembed_dcoord {x} (hx : 0 < dscale x) (ht : |x 0| ≤ π) :
    dembed (dcoord x) = x := by
  rw [dembed, ← coord_stereo, embed_coord, ESU.stereo.right_inv]
  · rw [ESU.stereo_target]; trivial
  · rwa [scale_stereo]
  · rwa [time_unstereo]

omit [Hyp.RealAPI] in
lemma stereo_shift (p t) : ESU.stereo (ESU.shift t p) = ESU.stereo p + tx t 0 := by
  rw [ESU.stereo_apply, ESU.stereo_apply, ESU.shift]
  refine spacetime_ext rfl ?_
  rw [sp_add, sp_tx, add_zero]
  change space _ = space _
  rw [space_vecT, space_vecT]

lemma dprincipal {x} (hx : 0 < dscale x) :
    ∃ k : ℤ, x = dembed (dcoord x) + tx (k * (2*π)) 0 := by
  rw [← scale_stereo] at hx
  obtain ⟨k, hk⟩ := principal hx
  refine ⟨k, ?_⟩
  rw [dembed, ← coord_stereo, ← stereo_shift, ← hk,
    ESU.stereo.right_inv (by rw [ESU.stereo_target]; trivial)]

lemma contDiff_dscale : ContDiff ℝ ∞ dscale := by
  rw [← funext scale_stereo]
  exact cm_flat_iff.mp ((cm_scale true).comp ESU.cd_stereo_symm)

lemma contDiff_dnumer : ContDiff ℝ ∞ dnumer := by
  rw [← funext numer_stereo]
  exact cm_flat_iff.mp ((cm_numer true).comp ESU.cd_stereo_symm)

lemma contDiffAt_dcoord {x} (hx : dscale x ≠ 0) : ContDiffAt ℝ ∞ dcoord x :=
  (contDiff_dscale.contDiffAt.inv hx).smul contDiff_dnumer.contDiffAt

lemma jac_dcoord {x} (hx : dscale x ≠ 0) :
    jacmat dcoord x = (dscale x)⁻¹ • dlor x := by
  have hs := scale_stereo_ne hx
  have hd := ((cmAt_coord hs).of_le (show 1 ≤ ∞ by decide)).cdAt (flat 4)
  rw [jacmat_eq_jac,
    show dcoord = coord true ∘ ESU.stereo.symm from (funext coord_stereo).symm,
    jac_comp x hd ESU.cd_stereo_symm.cdAt, jac_coord hs, scale_stereo,
    Matrix.smul_mul, mul_assoc, Hyp.coframe_unstereo, dlor]

lemma dscale_dembed_pos {X} (hx : valid X) : 0 < dscale (dembed X) := by
  rw [dscale_dembed hx]
  exact factor_pos X

variable [Hyp.API]

omit [Hyp.RealAPI] in
lemma contDiff_coframe : ContDiff ℝ ∞ (Hyp.coframe (F := ℝ)) :=
  contDiff_iff_contDiffAt.mpr fun x =>
    (Cal.niceM_real.mp (Hyp.nice_coframe x)).contDiffAt

lemma contDiffAt_dlor {x} (hx : dscale x ≠ 0) : ContDiffAt ℝ ∞ dlor x := by
  have h : ContDiffAt ℝ ∞ (lor true ∘ ESU.stereo.symm) x :=
    cmAt_flat_iff.mp ((cmAt_lor (scale_stereo_ne hx)).comp x ESU.cd_stereo_symm.cdAt)
  exact h.matrix_mul contDiff_coframe.contDiffAt

lemma smooth_lor_num : ∃ L : V 4 → Mat 4 4, ContDiff ℝ ∞ L ∧
    ∀ x, dscale x ≠ 0 → dscale x • dlor x = L x := by
  let m (p : ESU) :=
    scale true p • jacNum true p - vecMulVec (numer true p) (gradScale true p)
  have hm : Cm ESU ∞ m :=
    ((cm_scale true).smul (cm_jacNum true)).sub
      (cm_matrix.mpr fun i j =>
        ((cm_numer true).apply i).mul ((cm_gradScale true).apply j))
  refine ⟨_, (cm_flat_iff.mp (hm.comp ESU.cd_stereo_symm)).matrix_mul contDiff_coframe,
    fun x hx => ?_⟩
  rw [dlor, ← scale_stereo, lor, ← Matrix.smul_mul, smul_sub,
    ← smul_vecMulVec, scale_coord (scale_stereo_ne hx)]
  rfl

lemma dlor_orth {x} (hx : dscale x ≠ 0) :
    (dlor x)ᵀ * ESU.eta * dlor x = bg x := by
  rw [dlor, transpose_mul, ← mul_assoc, mul_assoc _ _ ESU.eta, mul_assoc _ _ (lor _ _),
    lor_orth (scale_stereo_ne hx)]
  have he : ESU.eta = Hyp.η4 := by
    unfold ESU.eta Hyp.η4
    congr 1
    funext i; fin_cases i <;> rfl
  rw [he]
  exact Hyp.co_metric x

lemma det_dlor {x} (hx : dscale x ≠ 0) :
    (dlor x).det = sph.factor (sp x) ^ 3 := by
  rw [dlor, det_mul, det_lor (scale_stereo_ne hx), one_mul]
  exact Hyp.det_coframe x

lemma unit_dlor {x} (hx : dscale x ≠ 0) : IsUnit (dlor x).det := by
  rw [det_dlor hx]
  exact (pow_ne_zero _ (sph.factor_pos _).ne').isUnit

lemma det_dcoord {x} (hx : dscale x ≠ 0) :
    (jacmat dcoord x).det = sph.factor (sp x) ^ 3 / dscale x ^ 4 := by
  rw [jac_dcoord hx, det_smul, Fintype.card_fin, inv_pow, det_dlor hx,
    div_eq_mul_inv, mul_comm]

lemma jac_dembed {X} (hx : valid X) :
    jacmat dembed X = factor X • (dlor (dembed X))⁻¹ := by
  have he : dcoord ∘ dembed =ᶠ[𝓝 X] id :=
    (show ∀ᶠ Y in 𝓝 X, valid Y from isOpen_valid.mem_nhds hx).mono fun _ => dcoord_dembed
  have hs := (dscale_dembed_pos hx).ne'
  have hh := he.jacmat_eq
  rw [jacmat_comp ((contDiffAt_dcoord hs).differentiableAt (by decide))
      ((contDiffAt_dembed hx).differentiableAt (by decide)),
    jacmat_id, jac_dcoord hs, dscale_dembed hx] at hh
  rw [← mul_one ((dlor _)⁻¹), ← hh, Matrix.smul_mul, Matrix.mul_smul, ← mul_assoc,
    nonsing_inv_mul _ (unit_dlor hs), one_mul, smul_inv_smul₀ (factor_pos X).ne']

lemma det_dembed {X} (hx : valid X) :
    (jacmat dembed X).det = density X := by
  rw [jac_dembed hx, det_smul, Fintype.card_fin, det_nonsing_inv,
    det_dlor (dscale_dembed_pos hx).ne', density, div_eq_mul_inv,
    Ring.inverse_eq_inv]

end

/-! ## Winding -/

lemma jac_affine {m n} (A : Mat n m) (b : V n) (x : V m) :
    jacmat (fun y => A *ᵥ y + b) x = A := by
  apply (matCL _ _).injective
  rw [matCL_jacmat]
  exact (((matCL _ _ A).hasFDerivAt).add_const b).fderiv

lemma jac_linear {m n} (A : Mat n m) (x : V m) :
    jac (flat m) (flat n) (matCL _ _ A) x = A := by
  have h := jac_affine A 0 x
  simp only [add_zero] at h
  exact h

lemma cd_linear {m n} (A : Mat n m) :
    Cd (flat m) (flat n) 1 (matCL _ _ A) :=
  fun _ => cdAt_flat_iff.mpr (matCL _ _ A).contDiff.contDiffAt

lemma wind_wind (x) : wind (wind x) = x + tx (2*π) 0 := by
  rw [wind, wind, sp_tx, neg_neg, tx_zero, add_assoc, ← two_mul]
  refine spacetime_ext rfl ?_
  rw [sp_tx, sp_add, sp_tx, add_zero]

lemma contDiff_wind : ContDiff ℝ ∞ wind :=
  ((contDiff_apply ℝ ℝ 0).add contDiff_const).tx contDiff_sp.neg

lemma windJac_mul (t v) : windJac *ᵥ tx t v = tx t (-v) := by
  change Collar.block _ _ _ _ *ᵥ Collar.put t v = Collar.put _ _
  rw [Collar.block_mulVec]
  simp [neg_mulVec]

lemma jac_wind (x) : jacmat wind x = windJac := by
  have he : wind = fun x => windJac *ᵥ x + tx π 0 := by
    funext x
    conv_rhs => rw [← tx_sp x, windJac_mul]
    rw [wind, ← tx_add, add_zero]
  rw [he]
  exact jac_affine ..

lemma factor_wind (x) : sph.factor (sp (wind x)) = sph.factor (sp x) := by
  rw [wind, sp_tx, sph.factor, neg_dotProduct, dotProduct_neg, neg_neg]
  rfl

lemma defZ_wind (x) : defZ (wind x) = defZ x := by rw [defZ, defZ, factor_wind]

lemma dscale_wind (x) : dscale (wind x) = - dscale x := by
  rw [dscale, dscale, factor_wind, wind, tx_zero, Real.cos_add_pi]
  change -_ - _ * (-x 3) = _
  rw [mul_neg]
  rarith

lemma dnumer_wind (x) : dnumer (wind x) = -(mirror *ᵥ dnumer x) := by
  rw [dnumer, defZ_wind, factor_wind, wind, tx_zero, Real.sin_add_pi]
  funext i
  rw [Pi.neg_apply, mirror, mulVec_diagonal]
  fin_cases i
  · exact congrArg Neg.neg (one_mul (Real.sin (x 0))).symm
  · change _ * (-x 1) = -(1 * (_ * x 1))
    rw [mul_neg, one_mul]
  · change _ * (-x 2) = -(1 * (_ * x 2))
    rw [mul_neg, one_mul]
  · change defZ x = -(-1 * defZ x)
    rw [neg_one_mul, neg_neg]

lemma dcoord_wind (x) : dcoord (wind x) = mirror *ᵥ dcoord x := by
  rw [dcoord, dcoord, dnumer_wind, dscale_wind, mulVec_smul, inv_neg, neg_smul_neg]

section
variable [Hyp.RealAPI]

lemma cdAt_dcoord {x} (hx : dscale x ≠ 0) : CdAt (flat 4) (flat 4) 1 dcoord x :=
  (cdAt_flat_iff.mpr (contDiffAt_dcoord hx)).of_le (by decide)

lemma dlor_wind {x} (hx : dscale x ≠ 0) :
    dlor (wind x) * windJac = -(mirror * dlor x) := by
  have hw : dscale (wind x) ≠ 0 := dscale_wind x ▸ neg_ne_zero.mpr hx
  have he : dcoord ∘ wind = matCL 4 4 mirror ∘ dcoord := funext dcoord_wind
  have hc : CdAt (flat 4) (flat 4) 1 wind x :=
    (cdAt_flat_iff.mpr contDiff_wind.contDiffAt).of_le (by decide)
  have h := congrArg (fun f => jac (flat 4) (flat 4) f x) he
  rw [jac_comp (M := flat 4) (f := wind) x (cdAt_dcoord hw) hc,
    jac_comp (M := flat 4) (f := dcoord) x (cd_linear mirror _) (cdAt_dcoord hx),
    jac_linear] at h
  simp only [← jacmat_eq_jac, jac_wind, jac_dcoord hx, jac_dcoord hw, dscale_wind] at h
  rw [inv_neg, Matrix.smul_mul, Matrix.mul_smul, neg_smul, neg_eq_iff_eq_neg, ← smul_neg] at h
  exact smul_right_injective _ (inv_ne_zero hx) h

lemma dscale_pt_neg {y : ℝ} (hy : |y| < 2) (t) {w : V 3} (hw : w ⬝ᵥ w = 1) :
    dscale (Collar.pt (-y) t w) = dscale (Collar.pt y t w) := by
  rw [← scale_stereo, ← scale_stereo, ← Hyp.mirror_pt hy hw, scale_mirror]

lemma dcoord_pt_neg {y : ℝ} (hy : |y| < 2) (t) {w : V 3} (hw : w ⬝ᵥ w = 1) :
    dcoord (Collar.pt (-y) t w) = mirror *ᵥ dcoord (Collar.pt y t w) := by
  rw [← coord_stereo, ← coord_stereo, ← Hyp.mirror_pt hy hw, coord_mirror]

omit [Hyp.RealAPI] in
lemma lor_jac {p} (hp : scale true p ≠ 0) :
    jac ESU (flat 4) (coord true) p * ESU.frame p =
      (scale true p)⁻¹ • lor true p := by
  rw [jac_coord hp, Matrix.smul_mul, mul_assoc, ESU.coframe_mul_frame, mul_one]

omit [Hyp.RealAPI] in
lemma lor_mirror {p} (hp : scale true p ≠ 0) :
    lor true (ESU.mirror p) * ESU.mirrorRot p = mirror * lor true p := by
  have hc {q} (hq : scale true q ≠ 0) :=
    ((cmAt_coord hq).cdAt (flat 4)).of_le (show 1 ≤ ∞ by decide)
  have hm : scale true (ESU.mirror p) ≠ 0 := by rwa [scale_mirror]
  have he : coord true ∘ ESU.mirror = matCL 4 4 mirror ∘ coord true := funext coord_mirror
  have h := congrArg (fun f => jac ESU (flat 4) f p * ESU.frame p) he
  rw [jac_comp (f := ESU.mirror) p (hc hm) ESU.cd_mirror.cdAt,
    jac_comp (f := coord true) p (cd_linear mirror _) (hc hp),
    jac_linear, mul_assoc, ESU.jac_mirror, ← mul_assoc, lor_jac hm,
    mul_assoc mirror, lor_jac hp, scale_mirror, Matrix.smul_mul, Matrix.mul_smul] at h
  exact smul_right_injective _ (inv_ne_zero hp) h

omit [Hyp.RealAPI] in
lemma radial_eq : radial = diagonal (Collar.put (-1 : ℝ) 1) := by
  rw [radial]
  congr 1
  funext i; fin_cases i <;> rfl

lemma collarLor_neg {y : ℝ} (hy : |y| < 2) {t} {w : V 3} (hw : w ⬝ᵥ w = 1)
    (hs : dscale (Collar.pt y t w) ≠ 0) :
    collarLor (-y) t w = mirror * collarLor y t w * radial := by
  rw [collarLor, collarLor, dlor, dlor, mul_assoc, Hyp.mirror_frame hy hw,
    ← Hyp.mirror_pt hy hw, ← mul_assoc, ← mul_assoc, lor_mirror (scale_stereo_ne hs), radial_eq]
  simp only [mul_assoc]

end

end
end

end OAI.MathematicalPhysics.VacuumCollapse.SmoothBranching.ADS.Dia.Proof
