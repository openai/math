module

public import OAI.MathematicalPhysics.VacuumCollapse.SmoothBranching.ADS.Tree.APICoreForm
public import OAI.MathematicalPhysics.VacuumCollapse.SmoothBranching.ADS.WaveWBaseNormal
import Mathlib.Analysis.Calculus.IteratedDeriv.FaaDiBruno
import Mathlib.Analysis.SpecialFunctions.Trigonometric.InverseDeriv

/-!
# A compact-group formula on pairs

This is the integral formula for the AdS quartic; cf. ADS `qquartic`.
It uses an auxiliary finite fiber, with two commuting spin actions.
Color X (`false`) mixes the legs complex-linearly; Y (`true`) uses
the conjugate of the second leg and acts the same way in these new
coordinates.

We use an angular integral only (no spectral decomposition).
The integral and its logarithmic-growth companion are called
`Main` and `Cone`. Their compressions are `mainOp` and `coneOp` on
ordinary pairs.

This file also includes quaternion angle calculus.
(Use `simp -proj` to avoid reduction of `S3.carrier` interfering
with simp lemma matching.) Rotation
`arc t r` has polar angle `t` (matrix uses half-angle), azimuth
`r`. The torus double coset is determined by the cosine `height`.
-/

namespace OAI.MathematicalPhysics.VacuumCollapse.SmoothBranching.ADS.Tree

set_option autoImplicit false

@[expose] public section
noncomputable section

open scoped Extensions.Matrix RealArith

open Matrix Spin MeasureTheory
open scoped Real ContDiff Topology Matrix.Norms.Elementwise ComplexConjugate
open scoped FastInstances FastInstances.Elementwise

sb_fix_matrix

namespace Spec

/-! ## Quaternion angles -/

def qa (p : S3) : ℂ := qmat p.1 0 0
def qb (p : S3) : ℂ := qmat p.1 0 1
def height (p : S3) : ℝ := ‖qa p‖^2 - ‖qb p‖^2

def quat (a b : ℂ) : V 4 := ofColumn (arr2 a (-conj b))

theorem qmat_quat (a b : ℂ) : qmat (quat a b) = mat2 a b (-conj b) (conj a) := by
  simp only [quat, qmat_ofColumn, arr2_0, arr2_1, map_neg, neg_neg, starRingEnd_self_apply]

theorem dot_quat (a b : ℂ) : quat a b ⬝ᵥ quat a b = ‖a‖^2 + ‖b‖^2 := by
  apply Complex.ofReal_injective
  rw [← det_qmat, qmat_quat, mat2_det, mul_neg, sub_neg_eq_add,
    Complex.mul_conj, Complex.mul_conj, Complex.normSq_eq_norm_sq,
    Complex.normSq_eq_norm_sq, Complex.ofReal_add]

def turn (r : ℝ) : S3 := ⟨quat (cis r) 0, by simp [dot_quat]⟩

def arc (t r : ℝ) : S3 :=
  ⟨quat (Real.cos (t/2)) (Real.sin (t/2) * cis r), by
    rw [dot_quat, norm_mul, norm_cis, mul_one, Complex.norm_real,
      Complex.norm_real, Real.norm_eq_abs, Real.norm_eq_abs, sq_abs, sq_abs,
      Real.cos_sq_add_sin_sq]⟩

def j : S3 := arc π 0

section

variable (p q : S3)

theorem qmat_ab : qmat p.1 = mat2 (qa p) (qb p) (-conj (qb p)) (conj (qa p)) := by
  rw [qa, qb, qmat_eq]
  simp only [mat2_00, mat2_01]
  congr 1 <;> apply Complex.ext <;> simp

theorem quat_ab : quat (qa p) (qb p) = p.1 := qmat_injective (by rw [qmat_quat, ← qmat_ab])

theorem quat_ext {p q : S3} (ha : qa p = qa q) (hb : qb p = qb q) : p = q :=
  Subtype.ext ((quat_ab p).symm.trans (by rw [ha, hb, quat_ab]))

theorem norm_ab : ‖qa p‖^2 + ‖qb p‖^2 = 1 := by
  rw [← dot_quat, quat_ab]
  exact p.2

theorem qa_mul : qa (p * q) = qa p * qa q - qb p * conj (qb q) := by
  rw [qa, S3.val_mul, qmat_mulQ, qmat_ab p, qmat_ab q, mat2_mul, mat2_00,
    mul_neg, ← sub_eq_add_neg]

theorem qb_mul : qb (p * q) = qa p * qb q + qb p * conj (qa q) := by
  rw [qb, S3.val_mul, qmat_mulQ, qmat_ab p, qmat_ab q, mat2_mul, mat2_01]

@[simp] theorem qa_inv : qa p⁻¹ = conj (qa p) := by rw [qa, S3.val_inv, qmat_conjQ]; rfl

@[simp] theorem qb_inv : qb p⁻¹ = -qb p := by
  rw [qb, S3.val_inv, qmat_conjQ, qmat_ab, mat2_conjTranspose, mat2_01, map_neg,
    starRingEnd_self_apply]

@[simp] theorem qa_one : qa 1 = 1 := by rw [qa, S3.val_one, qmat_oneQ]; rfl

@[simp] theorem qb_one : qb 1 = 0 := by rw [qb, S3.val_one, qmat_oneQ]; rfl

end

section

variable (t u r : ℝ)

@[simp] theorem qa_turn : qa (turn r) = cis r := by rw [qa, turn, qmat_quat]; rfl
@[simp] theorem qb_turn : qb (turn r) = 0 := by rw [qb, turn, qmat_quat]; rfl

theorem turn_add : turn (t + u) = turn t * turn u := by
  apply quat_ext <;> simp -proj [qa_mul, qb_mul, cis_add]

theorem turn_neg : turn (-r) = (turn r)⁻¹ := by apply quat_ext <;> simp -proj

@[simp] theorem turn_zero : turn 0 = 1 := by apply quat_ext <;> simp

@[simp] theorem qa_arc : qa (arc t r) = (Real.cos (t/2) : ℂ) := by rw [qa, arc, qmat_quat]; rfl

@[simp] theorem qb_arc : qb (arc t r) = Real.sin (t/2) * cis r := by rw [qb, arc, qmat_quat]; rfl

theorem arc_neg : arc (-t) r = (arc t r)⁻¹ := by
  apply quat_ext <;>
    simp -proj only [qa_arc, qb_arc, qa_inv, qb_inv, neg_div, Real.sin_neg, Real.cos_neg,
      Complex.ofReal_neg, neg_mul, Complex.conj_ofReal]

@[simp] theorem arc_zero : arc 0 r = 1 := by apply quat_ext <;> simp

theorem arc_add : arc (t+u) r = arc t r * arc u r := by
  have h : cis r * conj (cis r) = 1 := by rw [conj_cis, ← cis_add, add_neg_cancel, cis_zero]
  apply quat_ext
  · rw [qa_arc, qa_mul, qa_arc, qa_arc, qb_arc, qb_arc, map_mul, Complex.conj_ofReal,
      mul_mul_mul_comm _ (cis r), h, mul_one, add_div, Real.cos_add, Complex.ofReal_sub,
      Complex.ofReal_mul, Complex.ofReal_mul]
  · rw [qb_arc, qb_mul, qb_arc, qb_arc, qa_arc, qa_arc, Complex.conj_ofReal,
      add_div, Real.sin_add, Complex.ofReal_add, Complex.ofReal_mul, Complex.ofReal_mul]
    ring

theorem arc_periodic : Function.Periodic (arc t) (2 * π) := by
  intro r
  apply quat_ext
  · simp only [qa_arc]
  · rw [qb_arc, qb_arc, periodic_cis r]

theorem arc_add_pi : arc t (r+π) = arc (-t) r := by
  rw [arc_neg]
  apply quat_ext
  · rw [qa_arc, qa_inv, qa_arc, Complex.conj_ofReal]
  · rw [qb_arc, qb_inv, qb_arc, cis_add, cis_pi, mul_neg_one, mul_neg]

theorem turn_arc : turn u * arc t r = arc t (r + 2*u) * turn u := by
  apply quat_ext
  · simp -proj only [qa_mul, qa_turn, qb_turn, zero_mul, map_zero, mul_zero, sub_zero, qa_arc]
    exact mul_comm ..
  · simp -proj only [qb_mul, qa_turn, qb_turn, zero_mul, mul_zero, zero_add, add_zero, qb_arc]
    rw [mul_left_comm, mul_assoc, conj_cis, ← cis_add, ← cis_add]
    congr 2; rarith

@[simp] theorem qa_j : qa j = 0 := by rw [j, qa_arc, Real.cos_pi_div_two, Complex.ofReal_zero]

@[simp] theorem qb_j : qb j = 1 := by
  rw [j, qb_arc, Real.sin_pi_div_two, cis_zero, Complex.ofReal_one, one_mul]

theorem j_turn : j * turn r = turn (-r) * j := by apply quat_ext <;> simp -proj [qa_mul, qb_mul]

theorem j_arc : j * arc t r = arc t (-r) * j := by
  apply quat_ext
  · rw [qa_mul, qa_mul, qa_j, qb_j, one_mul, map_one, mul_one, zero_mul, mul_zero,
      qb_arc, qb_arc, map_mul, Complex.conj_ofReal, conj_cis]
  · rw [qb_mul, qb_mul, qa_j, qb_j, one_mul, map_zero, mul_zero, zero_mul,
      mul_one, zero_add, add_zero, qa_arc, qa_arc, Complex.conj_ofReal]

theorem qmat_turn : qmat (turn r).1 = diagonal (arr2 (cis r) (cis (-r))) := by
  rw [qmat_ab, qa_turn, qb_turn, conj_cis, map_zero, neg_zero]
  apply mat2_ext <;> rfl

theorem qmat_j : qmat j.1 = eps := by
  rw [qmat_ab, qa_j, qb_j, map_zero, map_one]; rfl

theorem height_arc : height (arc t r) = Real.cos t := by
  rw [height, qa_arc, qb_arc, norm_mul, norm_cis, mul_one, Complex.norm_real,
    Complex.norm_real, Real.norm_eq_abs, Real.norm_eq_abs, sq_abs, sq_abs]
  conv_rhs => rw [← add_halves t, Real.cos_add]
  rarith

end

/-- The spherical right triangle giving the radial second derivative. -/
theorem height_perp (t u : ℝ) :
    height (arc t 0 * arc u (π/2)) = Real.cos t * Real.cos u := by
  rw [height, qa_mul, qb_mul]
  simp only [qa_arc, qb_arc, cis_zero, cis_pi_div_two, map_mul, Complex.conj_ofReal,
    Complex.conj_I, mul_one, mul_neg, sub_neg_eq_add, ← Complex.normSq_eq_norm_sq,
    Complex.normSq_apply, Complex.add_re, Complex.add_im, Complex.mul_re, Complex.mul_im,
    Complex.ofReal_re, Complex.ofReal_im, Complex.I_re, Complex.I_im, mul_zero, zero_mul,
    mul_one, zero_add, add_zero, sub_zero]
  conv_rhs => rw [← add_halves t, ← add_halves u, Real.cos_add, Real.cos_add]
  rarith

theorem lin_quat : Lin (Function.uncurry quat) where
  map_add := by
    rintro ⟨a,b⟩ ⟨c,d⟩
    apply qmat_injective
    simp only [Function.uncurry, Prod.fst_add, Prod.snd_add, qmat_add, qmat_quat,
      mat2_add, map_add, neg_add]
  map_smul := by
    rintro x ⟨a,b⟩
    apply qmat_injective
    simp only [Function.uncurry, Prod.smul_fst, Prod.smul_snd, qmat_smul, qmat_quat,
      mat2_smul, Complex.real_smul, map_mul, Complex.conj_ofReal, mul_neg]

theorem contDiff_turn {n : ℕ∞ω} : ContDiff ℝ n (fun r ↦ (turn r).1) :=
  lin_quat.contDiff.comp (contDiff_cis.prodMk contDiff_const)

theorem contDiff_arc {n : ℕ∞ω} :
    ContDiff ℝ n (fun p : ℝ × ℝ ↦ (arc p.1 p.2).1) := by
  have h : ContDiff ℝ n (fun p : ℝ × ℝ ↦ p.1 / 2) := contDiff_fst.div_const _
  exact lin_quat.contDiff.comp <| (Complex.ofRealCLM.contDiff.comp h.cos).prodMk
    ((Complex.ofRealCLM.contDiff.comp h.sin).mul (contDiff_cis.comp contDiff_snd))

theorem continuous_turn : Continuous turn :=
  continuous_induced_rng.mpr ((contDiff_turn (n := 1)).continuous)

theorem continuous_arc : Continuous (Function.uncurry arc) :=
  continuous_induced_rng.mpr ((contDiff_arc (n := 1)).continuous)

private theorem phase_exists {z w : ℂ} (h : ‖z‖^2 = ‖w‖^2) :
    ∃ t, z = cis t * w := by
  have he := (sq_eq_sq₀ (norm_nonneg _) (norm_nonneg _)).mp h
  by_cases hw : w = 0
  · rw [hw, norm_zero, norm_eq_zero] at he
    exact ⟨0, by rw [he, hw, mul_zero]⟩
  have hu : ‖z / w‖ = 1 := by rw [norm_div, he, div_self (norm_ne_zero_iff.mpr hw)]
  exact ⟨(z/w).arg, by rw [cis_arg hu, div_mul_cancel₀ _ hw]⟩

theorem exists_turn_of_height {p q : S3} (h : height p = height q) :
    ∃ u v, p = turn u * q * turn v := by
  unfold height at h
  obtain ⟨a,ha⟩ : ∃ a, qa p = cis a * qa q :=
    phase_exists (by rarith [h, norm_ab p, norm_ab q])
  obtain ⟨b,hb⟩ : ∃ b, qb p = cis b * qb q :=
    phase_exists (by rarith [h, norm_ab p, norm_ab q])
  refine ⟨(a+b)/2,(a-b)/2,quat_ext ?_ ?_⟩
  · simp -proj only [qa_mul, qb_turn, map_zero, mul_zero, zero_mul, sub_zero, qa_turn]
    rw [mul_right_comm, ← cis_add, show (a+b)/2 + (a-b)/2 = a by rarith, ha]
  · simp -proj only [qb_mul, qb_turn, mul_zero, zero_mul, add_zero, zero_add, qa_turn]
    rw [mul_right_comm, conj_cis, ← cis_add, show (a+b)/2 + -((a-b)/2) = b by rarith, hb]

theorem height_mem (p : S3) : height p ∈ Set.Icc (-1) 1 := by
  unfold height
  exact ⟨by rarith [norm_ab p, sq_nonneg ‖qa p‖],
    by rarith [norm_ab p, sq_nonneg ‖qb p‖]⟩

theorem euler_angles (p : S3) :
    ∃ a b, p = turn a * arc (Real.arccos (height p)) 0 * turn b :=
  exists_turn_of_height (by rw [height_arc, Real.cos_arccos (height_mem p).1 (height_mem p).2])

/-- Second derivative in the azimuthal direction for a radial coefficient. -/
theorem perp_diff {E : Type*} [NormedAddCommGroup E] [NormedSpace ℝ E]
    (F : S3 → E) (hF : ∀ a b p, F (turn a * p * turn b) = F p)
    {t : ℝ} (ht : t ∈ Set.Ioo 0 π) (hc : ContDiffAt ℝ 2 (fun t ↦ F (arc t 0)) t) :
    iteratedDeriv 2 (fun u ↦ F (arc t 0 * arc u (π/2))) 0 =
      Real.cot t • deriv (fun t ↦ F (arc t 0)) t := by
  let f t := F (arc t 0)
  let g := f ∘ Real.arccos
  let x u := Real.cos t * Real.cos u
  have h (p : S3) : F p = g (height p) := by
    obtain ⟨a,b,he⟩ := euler_angles p
    exact (congrArg F he).trans (hF ..)
  have he : (fun u ↦ F (arc t 0 * arc u (π/2))) = g ∘ x :=
    funext fun u ↦ (h _).trans (by rw [height_perp]; rfl)
  have h0 : x 0 = Real.cos t := by simp [x]
  have hz : Real.arccos (x 0) = t := by rw [h0, Real.arccos_cos ht.1.le ht.2.le]
  have ht' := Set.Ioo_subset_Icc_self ht
  have ha : ContDiffAt ℝ 2 Real.arccos (x 0) :=
    Real.contDiffAt_arccos (by
      rw [h0, ← Real.cos_pi]
      exact (Real.strictAntiOn_cos ht' (Set.right_mem_Icc.mpr Real.pi_pos.le) ht.2).ne') (by
      rw [h0, ← Real.cos_zero]
      exact (Real.strictAntiOn_cos (Set.left_mem_Icc.mpr Real.pi_pos.le) ht' ht.1).ne)
  have hf : ContDiffAt ℝ 2 f (Real.arccos (x 0)) := hz.symm ▸ hc
  have hg : ContDiffAt ℝ 2 g (x 0) := hf.comp _ ha
  have hx : ContDiffAt ℝ 2 x 0 := (contDiff_const.mul Real.contDiff_cos).contDiffAt
  have dx : deriv x 0 = 0 := by simp [x]
  have ddx : iteratedDeriv 2 x 0 = -Real.cos t := by
    rw [iteratedDeriv_const_mul _ Real.contDiff_cos.contDiffAt]
    simp [iteratedDeriv_succ]
  have dg := ((hf.differentiableAt (by decide)).hasDerivAt.scomp (x 0)
    (ha.differentiableAt (by decide)).hasDerivAt).deriv
  rw [he, iteratedDeriv_scomp_two hg hx, dx, sq, mul_zero, zero_smul, zero_add,
    ddx, dg, smul_smul, Real.deriv_arccos, hz, h0]
  dsimp only
  rw [← Real.sin_sq,
    Real.sqrt_sq (Real.sin_pos_of_pos_of_lt_pi ht.1 ht.2).le, Real.cot_eq_cos_div_sin,
    neg_mul_neg, ← div_eq_mul_one_div]

end Spec

/-! ## Mixing

We use the condition `U * Uᴴ = 1` directly rather than bundling
unitary matrices. Thus Gram comparisons don't need coercions.
-/

section

variable (C D : Pr) (U Vv : CM 2)

theorem ext_cols {U V : CM 2} (h0 : U.col 0 = V.col 0) (h1 : U.col 1 = V.col 1) :
    U = V := by
  ext i k : 2
  fin_cases k
  · exact congrFun h0 i
  · exact congrFun h1 i

theorem pr_ext {C D : Pr}
    (h0 : asSpin C.1 = asSpin D.1) (h1 : asSpin C.2 = asSpin D.2) : C = D :=
  Prod.ext (asSpin_injective h0) (asSpin_injective h1)

@[simp] theorem col_asPairMat_zero : (asPairMat C).col 0 = asSpin C.1 := rfl

@[simp] theorem col_asPairMat_one : (asPairMat C).col 1 = asSpin C.2 := rfl

theorem asSpin_ofPairMat_fst : asSpin (ofPairMat U).1 = U.col 0 := asSpin_asReal _
theorem asSpin_ofPairMat_snd : asSpin (ofPairMat U).2 = U.col 1 := asSpin_asReal _

@[simp] theorem ofPairMat_asPairMat : ofPairMat (asPairMat C) = C :=
  Prod.ext (asReal_asSpin _) (asReal_asSpin _)

@[simp] theorem asPairMat_ofPairMat : asPairMat (ofPairMat U) = U :=
  ext_cols (asSpin_ofPairMat_fst _) (asSpin_ofPairMat_snd _)

theorem asPairMat_injective : Function.Injective asPairMat :=
  Function.LeftInverse.injective ofPairMat_asPairMat

theorem lin_asPairMat : Lin asPairMat where
  map_add _ _ := ext_cols (asSpin_add ..) (asSpin_add ..)
  map_smul _ _ := ext_cols (asSpin_smul ..) (asSpin_smul ..)

theorem lin_ofPairMat : Lin ofPairMat :=
  lin_asPairMat.of_inverse ofPairMat_asPairMat asPairMat_ofPairMat

theorem bil_mix : Bil mix :=
  (bil_matmul.pre lin_asPairMat Lin.id).post lin_ofPairMat

theorem asPairMat_mix : asPairMat (mix C U) = asPairMat C * U :=
  asPairMat_ofPairMat _

@[simp] theorem mix_one : mix C 1 = C :=
  asPairMat_injective (by rw [asPairMat_mix, mul_one])

theorem mix_mul : mix C (U * Vv) = mix (mix C U) Vv :=
  asPairMat_injective (by simp only [asPairMat_mix, mul_assoc])

theorem mix_col (k : Fin 2) : (asPairMat (mix C U)).col k =
    U 0 k • asSpin C.1 + U 1 k • asSpin C.2 := by
  rw [asPairMat_mix]
  funext i
  rw [col_apply, mul_apply, Fin.sum_univ_two, mul_comm _ (U 0 k), mul_comm _ (U 1 k)]
  rfl

theorem mix_fst : asSpin (mix C U).1 = U 0 0 • asSpin C.1 + U 1 0 • asSpin C.2 :=
  mix_col C U 0

theorem mix_snd : asSpin (mix C U).2 = U 0 1 • asSpin C.1 + U 1 1 • asSpin C.2 :=
  mix_col C U 1

def density (C : Pr) : CM 2 := asPairMat C * (asPairMat C)ᴴ

def densToFour (p : V 3 × ℝ) : V 4 := arr4 (-p.1 0) (p.1 1) (p.1 2) p.2

def densPack (p : V 3 × ℝ) : CM 2 := slash (densToFour p)

theorem lin_slash : Lin slash where
  map_add x y := by
    rw [slash_eq, slash_eq, slash_eq, mat2_add]
    congr 1 <;> apply Complex.ext <;> simp <;> rarith
  map_smul t x := by
    rw [slash_eq, slash_eq, ← Complex.coe_smul, mat2_smul]
    congr 1 <;> apply Complex.ext <;> simp <;> rarith

theorem lin_densToFour : Lin densToFour where
  map_add _ _ := ext_four (neg_add ..) rfl rfl rfl
  map_smul _ _ := ext_four (mul_neg ..).symm rfl rfl rfl

theorem lin_densPack : Lin densPack := lin_slash.comp lin_densToFour

theorem densPack_injective : Function.Injective densPack :=
  fun _ _ h ↦
    have he := slash_injective h
    Prod.ext (ext3 (neg_injective (congrFun he 0)) (congrFun he 1) (congrFun he 2))
      (congrFun he 3)

theorem densPack_leg (a : V 4) :
    densPack (tang a, rad a) = vecMulVec (asSpin a) (star (asSpin a)) := by
  rw [← slash_nullVec, nullVec_asSpin]; rfl

theorem density_eq : density C = densPack (total C, depth C) := by
  change density C = densPack ((tang C.1, rad C.1) + (tang C.2, rad C.2))
  rw [lin_densPack.map_add, densPack_leg, densPack_leg, density]
  ext i k : 2
  rw [mul_apply, Fin.sum_univ_two]; rfl

theorem density_eq_iff :
    density C = density D ↔ total C = total D ∧ depth C = depth D := by
  rw [density_eq, density_eq, densPack_injective.eq_iff, Prod.mk.injEq]

theorem densPack_fault (X : Quad) :
    densPack (fault X) = density X.1 - density X.2 := by
  rw [density_eq, density_eq, ← lin_densPack.map_sub]; rfl

theorem fault_zero_iff_density (X : Quad) :
    fault X = 0 ↔ density X.1 = density X.2 := by
  rw [← densPack_injective.eq_iff, densPack_fault, lin_densPack.map_zero, sub_eq_zero]

variable {U}

theorem density_mix (h : U * Uᴴ = 1) : density (mix C U) = density C := by
  rw [density, asPairMat_mix, conjTranspose_mul, mul_assoc, ← mul_assoc U, h, one_mul]
  rfl

theorem total_mix (h : U * Uᴴ = 1) : total (mix C U) = total C :=
  ((density_eq_iff ..).mp (density_mix _ h)).1

theorem depth_mix (h : U * Uᴴ = 1) : depth (mix C U) = depth C :=
  ((density_eq_iff ..).mp (density_mix _ h)).2

theorem pairing_total :
    pairing C D = total C 0 + total D 0 - total (C + D) 0 := by
  have h (A) : total A 0 = -(pairing A A) / 2 := by
    simp only [total, Pi.add_apply, tang_energy, pairing_prod, pairing_pi]
    rarith
  simp only [h, add_pairing, pairing_add, pairing_comm D C]
  rarith

theorem pairing_mix (h : U * Uᴴ = 1) :
    pairing (mix C U) (mix D U) = pairing C D := by
  rw [pairing_total, pairing_total, ← bil_mix.add_left, total_mix _ h, total_mix _ h, total_mix _ h]

end

namespace Spec

/-! ## Color actions -/

def rot (d : Bool) (p : S3) (C : Pr) : Pr :=
  flips (false, d) (mix (flips (false, d) C) (qmat p.1))

section

variable (d : Bool) (p q : S3) (C : Pr)

theorem rot_x : rot false p C = mix C (qmat p.1) := rfl

def flipB (C : Pr) : Pr := flips (false, true) C

@[simp] theorem flipB_flipB : flipB (flipB C) = C := flips_flips _ _

theorem rot_y : rot true p C = flipB (rot false p (flipB C)) := rfl

theorem flipB_rot : flipB (rot d p C) = rot (!d) p (flipB C) := by
  cases d
  · exact (rot_y .. |>.trans (by rw [flipB_flipB])).symm
  · rw [rot_y, flipB_flipB]; rfl

theorem lin_rot : Lin (rot d p) :=
  (lin_flips _).comp ((bil_mix.left _).comp (lin_flips _))

theorem rot_mul : rot d (p * q) C = rot d q (rot d p C) := by
  unfold rot
  rw [flips_flips, S3.val_mul, qmat_mulQ, mix_mul]

@[simp] theorem rot_one : rot d 1 C = C := by
  rw [rot, S3.val_one, qmat_oneQ, mix_one, flips_flips]

theorem qmat_unitary : qmat p.1 * (qmat p.1)ᴴ = 1 := by
  simpa only [S3.spin_one_degree] using S3.spin_unitary' 1 p

@[simp] theorem total_rot : total (rot d p C) = total C := by
  rw [rot, total_flips, total_mix _ (qmat_unitary p), total_flips]

theorem pairing_rot (D : Pr) : pairing (rot d p C) (rot d p D) = pairing C D := by
  rw [rot, rot, pairing_flips, pairing_mix _ _ (qmat_unitary p), pairing_flips]

theorem rot_x_fst : asSpin (rot false p C).1 =
    qa p • asSpin C.1 + (-conj (qb p)) • asSpin C.2 := by
  rw [rot_x, mix_fst, qmat_ab]; rfl

theorem rot_x_snd : asSpin (rot false p C).2 =
    qb p • asSpin C.1 + (conj (qa p)) • asSpin C.2 := by
  rw [rot_x, mix_snd, qmat_ab]; rfl

theorem rot_y_fst : asSpin (rot true p C).1 =
    qa p • asSpin C.1 + (-conj (qb p)) • star (asSpin C.2) := by
  change asSpin (rot false p (C.1, Spin.flip C.2)).1 = _
  rw [rot_x_fst, asSpin_flip]

theorem rot_y_snd : asSpin (rot true p C).2 =
    (conj (qb p)) • star (asSpin C.1) + qa p • asSpin C.2 := by
  change asSpin (Spin.flip (rot false p (C.1, Spin.flip C.2)).2) = _
  rw [asSpin_flip, rot_x_snd, asSpin_flip, star_add, star_smul, star_smul]
  simp only [star_star, Complex.star_def, starRingEnd_self_apply]

theorem rot_comm_xy :
    rot false p (rot true q C) = rot true q (rot false p C) := by
  apply pr_ext
  all_goals
    simp only [rot_x_fst, rot_x_snd, rot_y_fst, rot_y_snd, star_add, star_smul,
      Complex.star_def, starRingEnd_self_apply, map_neg]
    module

theorem rot_comm : rot d p (rot (!d) q C) = rot (!d) q (rot d p C) := by
  cases d
  · exact rot_comm_xy ..
  · exact (rot_comm_xy ..).symm

theorem rot_turn_x (r : ℝ) : rot false (turn r) C = phases (r, -r) C := by
  apply pr_ext
  · simp only [rot_x_fst, qa_turn, qb_turn, map_zero, neg_zero, zero_smul, add_zero,
      phases, asSpin_phase_cis]
  · simp only [rot_x_snd, qa_turn, qb_turn, zero_smul, zero_add, conj_cis,
      phases, asSpin_phase_cis]

theorem rot_turn_y (r : ℝ) : rot true (turn r) C = phases (r, r) C := by
  rw [rot_y, rot_turn_x]
  unfold flipB
  rw [flips_phases, flips_flips]
  simp only [signsAct, signAct_false, signAct_true, neg_neg]

theorem rot_j_x : rot false j C = (-C.2, C.1) := by
  apply pr_ext
  · rw [rot_x_fst, qa_j, qb_j, map_one, zero_smul, zero_add, neg_one_smul]
    exact (lin_asSpin.map_neg _).symm
  · rw [rot_x_snd, qa_j, qb_j, map_zero, zero_smul, one_smul, add_zero]

/-- Relative Weyl element flips both legs. -/
theorem rot_flipAll :
    rot true j⁻¹ (rot false j C) = flips (true, true) C := by
  rw [rot_j_x]
  apply pr_ext
  · rw [rot_y_fst, qa_inv, qb_inv, qa_j, qb_j, map_zero, map_neg, map_one, zero_smul,
      zero_add, neg_neg, one_smul]
    exact (asSpin_flip _).symm
  · rw [rot_y_snd, qa_inv, qb_inv, qa_j, qb_j, map_zero, map_neg, map_one, zero_smul,
      add_zero, neg_one_smul, lin_asSpin.map_neg, star_neg, neg_neg]
    exact (asSpin_flip _).symm

end

/-! ## Fiber

Block `!d` carries spin-8 for color `d`. Here 8 is a polynomial
degree; dimension 9.
-/

abbrev Fi := Bool × Spin.Ix 8
abbrev Fib := Fi → ℂ

def corner (s : Signs) : Fi :=
  (xor s.1 s.2, if s.1 then Fin.last 8 else 0)

def crossBlock (i : Fi) : Fi := (!i.1, i.2)

def swapFib (v : Fib) : Fib := fun i ↦ v (crossBlock i)

def block (d : Bool) (p : S3) (b : Bool) : CM (8+1) :=
  if b = d then 1 else S3.spin 8 p

def blocks (M : Bool → CM (8+1)) : Matrix Fi Fi ℂ :=
  .of fun i k ↦ if i.1 = k.1 then M i.1 i.2 k.2 else 0

def rep (d : Bool) (p : S3) : Matrix Fi Fi ℂ := blocks (block d p)

theorem corner_injective : Function.Injective corner := by
  rintro ⟨_|_,_|_⟩ ⟨_|_,_|_⟩ <;> decide

@[simp] theorem crossBlock_crossBlock (i : Fi) : crossBlock (crossBlock i) = i := by
  simp [crossBlock]

@[simp] theorem swapFib_swapFib (v : Fib) : swapFib (swapFib v) = v := by
  funext i; rw [swapFib, swapFib, crossBlock_crossBlock]

theorem crossBlock_corner (s : Signs) :
    crossBlock (corner s) = corner (s.1, !s.2) := by
  rcases s with ⟨_|_,_|_⟩ <;> rfl

theorem sum_crossBlock {M : Type*} [AddCommMonoid M] (f : Fi → M) :
    ∑ i, f (crossBlock i) = ∑ i, f i :=
  Equiv.sum_comp (Equiv.mk crossBlock crossBlock crossBlock_crossBlock crossBlock_crossBlock) f

section

variable (M N : Bool → CM (8+1))

theorem blocks_apply (i k : Fi) :
    blocks M i k = if i.1 = k.1 then M i.1 i.2 k.2 else 0 := rfl

theorem blocks_one : blocks (fun _ ↦ 1) = 1 := by
  apply Matrix.ext
  rintro ⟨b,i⟩ ⟨c,k⟩
  by_cases h : b = c <;> simp [blocks_apply, one_apply, h]

theorem blocks_sum (i : Fi) (v : Fib) :
    ∑ k, blocks M i k * v k = ∑ k, M i.1 i.2 k * v (i.1,k) := by
  simp only [Fintype.sum_prod_type, blocks_apply, ite_mul, zero_mul,
    ← Finset.ite_sum_zero, Finset.sum_ite_eq, Finset.mem_univ, ite_true]

theorem blocks_mul :
    blocks (fun b ↦ M b * N b) = blocks M * blocks N := by
  apply Matrix.ext
  intro i k
  rw [mul_apply, blocks_apply, blocks_sum M i (fun j ↦ blocks N j k)]
  by_cases h : i.1 = k.1 <;> simp [blocks_apply, h, mul_apply]

theorem blocks_adjoint :
    blocks (fun b ↦ (M b)ᴴ) = (blocks M)ᴴ := by
  apply Matrix.ext
  intro i k
  rw [conjTranspose_apply, blocks_apply, blocks_apply]
  by_cases h : i.1 = k.1
  · simp [h]
  · rw [ite_eq_right h, ite_eq_right (Ne.symm h), star_zero]

end

section

variable (d : Bool) (p q : S3)

@[simp] theorem rep_one : rep d 1 = 1 := by
  unfold rep
  rw [← blocks_one]
  exact congrArg blocks (funext fun b ↦ by simp -proj [block, S3.spin_one])

theorem rep_mul : rep d (p * q) = rep d p * rep d q := by
  unfold rep
  rw [← blocks_mul]
  refine congrArg blocks (funext fun b ↦ ?_)
  by_cases h : b = d <;> simp -proj [block, h, S3.spin_mul]

theorem rep_inv : rep d p⁻¹ = (rep d p)ᴴ := by
  unfold rep
  rw [← blocks_adjoint]
  refine congrArg blocks (funext fun b ↦ ?_)
  by_cases h : b = d <;> simp -proj [block, h, S3.spin_inv]

theorem rep_unitary : (rep d p)ᴴ * rep d p = 1 := by
  rw [← rep_inv, ← rep_mul, inv_mul_cancel, rep_one]

theorem rep_comm :
    rep d p * rep (!d) q = rep (!d) q * rep d p := by
  unfold rep
  rw [← blocks_mul, ← blocks_mul]
  refine congrArg blocks (funext fun b ↦ ?_)
  cases b <;> cases d <;> simp [block]

set_option backward.isDefEq.respectTransparency.types false in
theorem rep_crossBlock (i k : Fi) :
    rep d p (crossBlock i) (crossBlock k) = rep (!d) p i k := by
  rw [rep, blocks_apply, rep, blocks_apply]
  have h : ((!i.1) = d) = (i.1 = (!d)) := by cases d <;> cases i.1 <;> decide
  simp [crossBlock, block, h]

theorem rep_swapFib (v : Fib) :
    rep d p *ᵥ swapFib v = swapFib (rep (!d) p *ᵥ v) := by
  funext i
  obtain ⟨i,rfl⟩ := show ∃ k, i = crossBlock k from ⟨_, (crossBlock_crossBlock i).symm⟩
  rw [mulVec, dotProduct, ← sum_crossBlock]
  simp only [rep_crossBlock, swapFib, crossBlock_crossBlock]
  rfl

end

/-! ## Operators -/

abbrev FibFn := Pr → Fib
abbrev FibOp := FibFn → FibFn

/-- Rotation representation, with simultaneous action on arguments and fiber. -/
def R (d : Bool) (p : S3) (F : FibFn) : FibFn :=
  fun C ↦ rep d p *ᵥ F (rot d p C)

def Swap (F : FibFn) : FibFn :=
  fun C ↦ swapFib (F (flipB C))

def WeightZero (F : FibFn) : Prop := ∀ d t, R d (turn t) F = F

structure Invariant (F : FibFn) : Prop where
  weight : WeightZero F
  swap : Swap F = F
  weyl (d : Bool) : R d j F = F

/-- Corner extension without projection. -/
def embed (f : PairFn) : FibFn :=
  fun C i ↦ (∑ s, if i = corner s then f (flips s C) else 0) / 2

def liftPair (f : PairFn) : FibFn := embed (project f)

def dropPair (F : FibFn) : PairFn := fun C ↦ 2 * F C (corner noFlips)

def compress (H : FibOp) : PairOp := fun f ↦ dropPair (H (liftPair f))

def ip (F G : FibFn) : ℂ := ∫ C, star (F C) ⬝ᵥ G C

/-- Averaged rotation. -/
def A (d : Bool) (t : ℝ) (F : FibFn) : FibFn :=
  fun C ↦ ∫ r, R d (arc t r) F C ∂angle

/-- Rotation generator. -/
def gen (d : Bool) (r : ℝ) (F : FibFn) : FibFn :=
  fun C ↦ deriv (fun t ↦ R d (arc t r) F C) 0

def genSq (d : Bool) (r : ℝ) (F : FibFn) : FibFn :=
  gen d r (gen d r F)

/-- Positive angular Laplacian (horizontal directions). -/
def Cas (d : Bool) (F : FibFn) : FibFn :=
  -(genSq d 0 F + genSq d (π/2) F)

/-- After subtracting constant and quadratic terms. -/
def remainderOp (d : Bool) (t : ℝ) (F : FibFn) : FibFn :=
  A d t F - F + (Real.sin t ^ 2 / 4) • Cas d F

def mainDensity (t : ℝ) (F : FibFn) : FibFn :=
  (4 / Real.sin t ^ 3) •
    (A false t (remainderOp true t F) + A true t (remainderOp false t F))

def coneDensity (t : ℝ) (F : FibFn) : FibFn :=
  (8 / Real.sin t ^ 3) •
    (A false t (A true t F) - F + (Real.sin t ^ 2 / 4) • (Cas false F + Cas true F))

def Main (F : FibFn) : FibFn :=
  fun C ↦ ∫ t in (0:ℝ)..π/2, mainDensity t F C

def Cone (F : FibFn) : FibFn :=
  fun C ↦ ∫ t in (0:ℝ)..π/2, coneDensity t F C

def mainOp : PairOp := compress Main

def coneOp : PairOp := compress Cone

section

variable (F : FibFn) (d : Bool) (p q : S3)

theorem R_mul : R d (p*q) F = R d p (R d q F) := by
  funext C
  rw [R, rep_mul, rot_mul, ← mulVec_mulVec]
  rfl

@[simp] theorem R_one : R d 1 F = F := by
  funext C
  rw [R, rep_one, rot_one, one_mulVec]

theorem R_comm : R d p (R (!d) q F) = R (!d) q (R d p F) := by
  funext C
  simp only [R, mulVec_mulVec]
  rw [rep_comm, rot_comm d]

theorem R_swap : R d p (Swap F) = Swap (R (!d) p F) := by
  funext C
  rw [R, Swap, flipB_rot, rep_swapFib]
  rfl

@[simp] theorem Swap_Swap : Swap (Swap F) = F := by
  funext C
  rw [Swap, Swap, flipB_flipB, swapFib_swapFib]

end

theorem embed_corner (f : PairFn) (C : Pr) (s : Signs) :
    embed f C (corner s) = f (flips s C) / 2 := by
  simp [embed, corner_injective.eq_iff]

@[simp] theorem dropPair_embed (f : PairFn) : dropPair (embed f) = f := by
  funext C
  rw [dropPair, embed_corner, show flips noFlips C = C from rfl]
  ring

end Spec

/-! ## Interfaces -/

def pairFormula (q d : ℝ) : PairOp :=
  (q : ℂ) • Spec.mainOp + (d : ℂ) • project

namespace Spec

/-- Analytic and algebraic properties of the compact integral. -/
class MainAPI : Prop where
  liftPair_tame : TameOp 0 liftPair
  dropPair_tame : TameOp 0 dropPair
  main_tame : TameOp 8 Main
  mainOp_tame : TameOp 8 mainOp
  lift_invariant ⦃f⦄ : Rapid f → Invariant (liftPair f)
  main_invariant ⦃F⦄ : Rapid F → Invariant F → Invariant (Main F)
  ip_main ⦃F G⦄ : Rapid F → Rapid G → ip (Main F) G = ip F (Main G)
  ip_drop ⦃f F⦄ : Rapid f → Rapid F → Invariant F →
    ip2 f (dropPair F) = ip (liftPair f) F
  pair_mainOp : IsPairOp mainOp
  herm_mainOp : Hermitian mainOp
  rapid_density (t : ℝ) ⦃F⦄ : Rapid F → Rapid (mainDensity t F)
  density_bound (n : ℕ) : ∃ C, 0 < C ∧ ∀ ⦃t⦄, t ∈ Set.Icc (0:ℝ) (π/2) →
    ∀ ⦃F⦄, Rapid F → spn n (mainDensity t F) ≤ C * t * spn (n+8) F
  continuous_density ⦃F⦄ : Rapid F → ∀ C,
    ContinuousOn (fun t ↦ mainDensity t F C) (Set.Icc 0 (π/2))

end Spec

/-- The exact quartic formula in half-cycle normalization.
Use with the canonical normalization choices in assembly. -/
class Quartet [SecNorm] [OptNorm] where
  dShift : ℝ
  formula : Represents (pairFormula qOpt dShift) actualB

end
end

end OAI.MathematicalPhysics.VacuumCollapse.SmoothBranching.ADS.Tree
