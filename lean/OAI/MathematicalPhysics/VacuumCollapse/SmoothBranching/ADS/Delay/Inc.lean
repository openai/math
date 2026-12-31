module

public import OAI.MathematicalPhysics.VacuumCollapse.SmoothBranching.ADS.Delay.Rays
public import OAI.MathematicalPhysics.VacuumCollapse.SmoothBranching.ADS.CommonEmptyPeterAlgebra
public import OAI.MathematicalPhysics.VacuumCollapse.SmoothBranching.ADS.WGeo.Ray.FlowAPI

/-!
# Twistor incidence: proof

We prove the incidence theorem of `Delay.Rays`, including its quantitative
properties. We also set up some spinor identities used later. The key to the
calculations is the Hopf square `N v`: this is a momentum vector of energy
`E v` (squared spinor norm), with `E + psigma N = 2 vv†`.
-/

namespace OAI.MathematicalPhysics.VacuumCollapse.SmoothBranching.ADS.Delay.Inc

set_option autoImplicit false
@[expose] public section
noncomputable section

section
open scoped RealArith

open WGeo Spin Matrix
open scoped ComplexConjugate ContDiff
open Complex (I)

/-! ## Hopf algebra -/

def N (v : CV 2) : V 3 := (2 : ℝ) • space (nullVec v)

def E (v : CV 2) : ℝ := 2 * nullVec v 0

variable (v w : CV 2)

lemma dot_E : star v ⬝ᵥ v = (E v : ℂ) := by
  rw [E, Complex.ofReal_mul, Complex.ofReal_ofNat, nullVec_time]

lemma E_asSpin (x : V 4) : E (asSpin x) = x ⬝ᵥ x :=
  Complex.ofReal_injective (by rw [← dot_E, dot_asSpin_self])

lemma E_nonneg : 0 ≤ E v := by
  rw [← asSpin_asReal v, E_asSpin, ← rad_sq]
  exact sq_nonneg _

lemma E_pos {v : CV 2} (hv : v ≠ 0) : 0 < E v := by
  rw [← asSpin_asReal v, E_asSpin, ← rad_sq]
  exact pow_pos (rad_pos_iff.mpr ((asSpinCLE.symm.map_ne_zero_iff).mpr hv)) _

lemma dot_N : N v ⬝ᵥ N v = E v ^ 2 := by
  rw [N, smul_dotProduct, dotProduct_smul, ← nullVec_null, E, smul_eq_mul, smul_eq_mul]
  rarith

lemma rad_N : rad (N v) = E v := by rw [rad, dot_N, Real.sqrt_sq (E_nonneg v)]

lemma eig_N : psigma (N v) *ᵥ v = (E v : ℂ) • v := by
  rw [N, psigma_smul, smul_mulVec, psigma_nullVec, smul_smul, E, Complex.ofReal_mul]

lemma sigma_N : psigma (N v) =
    (2 : ℂ) • vecMulVec v (star v) - (E v : ℂ) • (1 : CM 2) := by
  rw [N, psigma_smul, ← slash_nullVec, slash, smul_add, smul_smul, Complex.ofReal_ofNat,
    E, Complex.ofReal_mul, Complex.ofReal_ofNat, add_sub_cancel_left]

lemma dot_sigma (u : V 3) : star v ⬝ᵥ psigma u *ᵥ v = (↑(u ⬝ᵥ N v) : ℂ) := by
  simpa only [dual, vecT_zero, space_vecT, Complex.ofReal_zero, neg_zero, zero_smul, zero_add,
    zero_mul, N, dotProduct_smul, smul_eq_mul] using dot_dual_mulVec (vecT 0 u) v

lemma dot_hopf : N w ⬝ᵥ N v = 2 * ‖star v ⬝ᵥ w‖ ^ 2 - E w * E v := by
  apply Complex.ofReal_injective
  rw [← dot_sigma, sigma_N, sub_mulVec, smul_mulVec, smul_mulVec, vecMulVec_mulVec,
    op_smul_eq_smul, one_mulVec, dotProduct_sub, dotProduct_smul, dotProduct_smul,
    dotProduct_smul, dot_E, star_dotProduct w v, smul_eq_mul, smul_eq_mul, smul_eq_mul,
    Complex.star_def, mul_comm (conj _), Complex.mul_conj, ← Complex.normSq_eq_norm_sq]
  push_cast
  rfl

lemma E_smul (z : ℂ) : E (z • v) = ‖z‖ ^ 2 * E v := by
  apply Complex.ofReal_injective
  rw [← Complex.normSq_eq_norm_sq, Complex.ofReal_mul, ← dot_E, ← dot_E, star_smul,
    smul_dotProduct, dotProduct_smul, smul_eq_mul, smul_eq_mul, ← mul_assoc,
    Complex.star_def, mul_comm (conj _), Complex.mul_conj]

lemma N_smul (z : ℂ) : N (z • v) = ‖z‖ ^ 2 • N v := by
  have h (u : V 3) : u ⬝ᵥ N (z • v) = u ⬝ᵥ (‖z‖ ^ 2 • N v) := by
    apply Complex.ofReal_injective
    rw [dotProduct_smul, smul_eq_mul, ← Complex.normSq_eq_norm_sq, Complex.ofReal_mul,
      ← dot_sigma, ← dot_sigma, mulVec_smul, star_smul, smul_dotProduct, dotProduct_smul,
      smul_eq_mul, smul_eq_mul, ← mul_assoc, Complex.star_def, mul_comm (conj _), Complex.mul_conj]
  funext i
  simpa using h (Pi.single i 1)

lemma dot_bound : ‖star v ⬝ᵥ w‖ ^ 2 ≤ E v * E w := by
  have h := dotProduct_le (N w) (N v)
  rw [dot_hopf, rad_N, rad_N] at h
  rarith [h]

lemma norm_cast_sq (r : ℝ) : ‖(r : ℂ)‖ ^ 2 = r ^ 2 := by
  rw [Complex.norm_real, Real.norm_eq_abs, sq_abs]

lemma onto_N (u : V 3) : ∃ v, N v = u := by
  obtain ⟨s, hs, h⟩ : ∃ s, s ≠ 0 ∧ slash (vecT (-(rad u)) u) *ᵥ s = 0 :=
    exists_mulVec_eq_zero_iff.mpr (by
      rw [det_slash, vecT_zero, space_vecT, neg_sq, rad_sq, sub_self, Complex.ofReal_zero])
  let c := Real.sqrt (rad u / E s)
  let v := (c : ℂ) • s
  have he : E v = rad u := by
    rw [E_smul, norm_cast_sq, Real.sq_sqrt (div_nonneg (rad_nonneg _) (E_nonneg _)),
      div_mul_cancel₀ _ (E_pos hs).ne']
  have hv := congrArg (star v ⬝ᵥ ·) (show slash (vecT (-(rad u)) u) *ᵥ v = 0 by
    rw [mulVec_smul, h, smul_zero])
  beta_reduce at hv
  rw [slash, vecT_zero, space_vecT, add_mulVec, smul_mulVec, one_mulVec, dotProduct_add,
    dotProduct_smul, dot_E, dot_sigma, he, dotProduct_zero, smul_eq_mul,
    ← Complex.ofReal_mul, ← Complex.ofReal_add, Complex.ofReal_eq_zero] at hv
  refine ⟨v, sub_eq_zero.mp (dotProduct_self_eq_zero.mp ?_)⟩
  rw [sub_dotProduct, dotProduct_sub, dotProduct_sub, dot_N, he, ← rad_sq u, dotProduct_comm (N v)]
  rarith [hv]

variable (q : V 4)

lemma conj_mul : mulQ (conjQ q) q = (q ⬝ᵥ q) • oneQ := by
  rw [conj_mulQ, oneQ, ← packQ_smul, smul_zero, mul_one]

lemma unitQ : (qmat q)ᴴ * qmat q = ((q ⬝ᵥ q : ℝ) : ℂ) • (1 : CM 2) := by
  rw [← qmat_conjQ, ← qmat_mulQ, conj_mul, qmat_smul, qmat_oneQ]

lemma conj_conj : conjQ (conjQ q) = q :=
  qmat_injective (by rw [qmat_conjQ, qmat_conjQ, conjTranspose_conjTranspose])

lemma mul_conj : mulQ q (conjQ q) = (q ⬝ᵥ q) • oneQ := by
  simpa only [conj_conj, dot_conjQ] using conj_mul (conjQ q)

lemma unitQ' : qmat q * (qmat q)ᴴ = ((q ⬝ᵥ q : ℝ) : ℂ) • (1 : CM 2) := by
  rw [← qmat_conjQ, ← qmat_mulQ, mul_conj, qmat_smul, qmat_oneQ]

lemma E_qmat : E (qmat q *ᵥ v) = (q ⬝ᵥ q) * E v := by
  apply Complex.ofReal_injective
  rw [← dot_E, star_mulVec, ← dotProduct_mulVec, mulVec_mulVec, unitQ, smul_mulVec, one_mulVec,
    dotProduct_smul, dot_E, Complex.ofReal_mul, smul_eq_mul]

lemma N_qmat : packQ (N (qmat q *ᵥ v)) 0 =
    mulQ (mulQ q (packQ (N v) 0)) (conjQ q) := by
  apply qmat_injective
  rw [qmat_mulQ, qmat_mulQ, qmat_conjQ, qmat_axis, qmat_axis, sigma_N, sigma_N, E_qmat,
    mul_smul_comm, smul_mul_assoc, mul_sub, mul_smul_comm, mul_smul_comm, mul_vecMulVec,
    sub_mul, smul_mul_assoc, vecMulVec_mul, star_mulVec, mul_one, smul_mul_assoc, unitQ',
    smul_smul, Complex.ofReal_mul, mul_comm (E v : ℂ)]

variable (a : S3)

lemma rotate_N : N (qmat a.1 *ᵥ v) = S3.rotate a *ᵥ N v := by
  rw [S3.rotate_mulVec, S3.adj, S3.val_inv, ← N_qmat, imQ_packQ]

lemma uQ : (qmat a.1)ᴴ * qmat a.1 = 1 := by rw [unitQ, a.2, Complex.ofReal_one, one_smul]
lemma uQ' : qmat a.1 * (qmat a.1)ᴴ = 1 := by rw [unitQ', a.2, Complex.ofReal_one, one_smul]

lemma uE : E (qmat a.1 *ᵥ v) = E v := by rw [E_qmat, a.2, one_mul]

lemma uE' : E ((qmat a.1)ᴴ *ᵥ v) = E v := by rw [← qmat_conjQ, ← S3.val_inv, uE]

lemma dot_u {M : CM 2} (h : Mᴴ * M = 1) :
    star (M *ᵥ v) ⬝ᵥ M *ᵥ w = star v ⬝ᵥ w := by
  rw [star_mulVec, ← dotProduct_mulVec, mulVec_mulVec, h, one_mulVec]

lemma dot_colQ : colQ v ⬝ᵥ colQ v = E v :=
  Complex.ofReal_injective ((dot_ofColumn v).trans (dot_E v))

lemma col_mulQ : colQ (qmat q *ᵥ v) = mulQ q (colQ v) := by
  change ofColumn _ = mulQ q (ofColumn v)
  nth_rw 1 [← qmat_ofColumn_col v]
  change ofColumn ((qmat q * qmat (ofColumn v)).col 0) = _
  rw [← qmat_mulQ, ofColumn_qmat]

lemma col_inj : Function.Injective colQ :=
  Function.LeftInverse.injective (g := fun q => (qmat q).col 0) qmat_ofColumn_col

/-! ## Phase and wall conventions -/

def cis (t : ℝ) : ℂ := Complex.exp (I * t)

lemma cis_zero : cis 0 = 1 := by simp [cis]

lemma cis_add (s t : ℝ) : cis (s + t) = cis s * cis t := by
  simp only [cis, Complex.ofReal_add, mul_add, Complex.exp_add]

lemma conj_cis (t : ℝ) : conj (cis t) = cis (-t) := by
  rw [cis, ← Complex.exp_conj, map_mul, Complex.conj_I, Complex.conj_ofReal, cis,
    Complex.ofReal_neg, neg_mul, mul_neg]

lemma norm_cis (t : ℝ) : ‖cis t‖ = 1 := by simp [cis, Complex.norm_exp]

lemma exp_neg (t : ℝ) : Complex.exp (-I * t) = cis (-t) := by
  rw [cis, Complex.ofReal_neg, neg_mul, mul_neg]

lemma E_cis (t : ℝ) : E (cis t • v) = E v := by rw [E_smul, norm_cis, one_pow, one_mul]
lemma N_cis (t : ℝ) : N (cis t • v) = N v := by rw [N_smul, norm_cis, one_pow, one_smul]

def e3 : V 3 := Pi.single 2 1

lemma e3_dot : e3 ⬝ᵥ e3 = 1 := by simp [e3]

def kAxis : S3 := ⟨packQ e3 0, by rw [dot_packQ, e3_dot, zero_mul, add_zero]⟩

lemma k_inv : kAxis⁻¹ = -kAxis := by
  apply Subtype.ext
  rw [S3.val_inv]
  change conjQ (packQ e3 0) = -packQ e3 0
  rw [conjQ, imQ_packQ, reQ_packQ, ← packQ_neg, neg_zero]

lemma k_mat : qmat kAxis.1 = -eps := by
  change qmat (packQ e3 0) = _
  rw [qmat_axis, e3, psigma_single]
  change _ • mat2 _ _ _ _ = -mat2 _ _ _ _
  rw [mat2_smul, mat2_neg]
  simp

lemma isq : (Real.sqrt 2)⁻¹ ^ 2 = 1 / 2 := by
  rw [inv_pow, Real.sq_sqrt (by norm_num), one_div]

lemma wallQ : Grav.wallQuarterQ = (Real.sqrt 2)⁻¹ • packQ (-e3) 1 := by
  simp [Grav.wallQuarterQ, packQ, e3]

def quarter : S3 := ⟨Grav.wallQuarterQ, by
  rw [wallQ, smul_dotProduct, dotProduct_smul, dot_packQ, neg_dotProduct, dotProduct_neg,
    neg_neg, e3_dot, smul_eq_mul, smul_eq_mul]
  rarith [isq]⟩

lemma quarter_sq : quarter * quarter = kAxis⁻¹ := by
  rw [k_inv]
  apply Subtype.ext
  change mulQ Grav.wallQuarterQ Grav.wallQuarterQ = -packQ e3 0
  rw [wallQ, smul_mulQ, mulQ_smul, smul_smul, ← sq, isq]
  apply Qext
  · rw [imQ_smul, mulQ_im, imQ_packQ, reQ_packQ, cross3_self, imQ_neg, imQ_packQ, add_zero,
      one_smul, ← two_smul ℝ, smul_smul]
    norm_num
  · rw [reQ_smul, mulQ_re, imQ_packQ, reQ_packQ, neg_dotProduct, dotProduct_neg, neg_neg,
      e3_dot, reQ_neg, reQ_packQ]
    norm_num

local notation "P" => Grav.wallQuarter

lemma asP : P = qmat quarter.1 := rfl

lemma P_sq : P * P = eps := by
  rw [asP, ← qmat_mulQ, ← S3.val_mul, quarter_sq, k_inv]
  change qmat (-kAxis.1) = _
  rw [qmat_neg, k_mat, neg_neg]

lemma P_adj_sq : Pᴴ * Pᴴ = -eps := by
  rw [asP, ← conjTranspose_mul, ← qmat_mulQ, ← qmat_conjQ, ← S3.val_mul, ← S3.val_inv,
    quarter_sq, inv_inv, k_mat]

lemma P_def : P = ((Real.sqrt 2)⁻¹ : ℝ) • ((1 : CM 2) + I • psigma e3) := by
  rw [Grav.wallQuarter, wallQ, qmat_smul, qmat, imQ_packQ, reQ_packQ, Complex.ofReal_one,
    one_smul]
  rw [← neg_one_smul ℝ e3, psigma_smul, Complex.ofReal_neg, Complex.ofReal_one, neg_one_smul,
    smul_neg, sub_neg_eq_add]
  exact IsScalarTower.algebraMap_smul (M := CM 2) (R := ℝ) ℂ _ _

lemma P_adj : Pᴴ = ((Real.sqrt 2)⁻¹ : ℝ) • ((1 : CM 2) - I • psigma e3) := by
  rw [P_def, conjTranspose_smul, conjTranspose_add, conjTranspose_one, conjTranspose_smul,
    Complex.star_def, Complex.conj_I, star_trivial, psigma_conjTranspose, neg_smul,
    ← sub_eq_add_neg]

/-! ## Twistor norms and incidence -/

variable (Z W : Tw)

-- Hermitian symplectic pairing: left minus right

lemma icross : star (left Z) ⬝ᵥ left W - star (right Z) ⬝ᵥ right W = I * crossX Z W := by
  rw [left, left, right, right, asP, dot_u _ _ (uQ _),
    dot_u _ _ (by rw [conjTranspose_conjTranspose, uQ']), crossX]
  simp only [star_smul, star_add, star_sub, smul_dotProduct, add_dotProduct, sub_dotProduct,
    dotProduct_smul, dotProduct_add, dotProduct_sub, Complex.star_def, Complex.conj_I, map_inv₀,
    map_ofNat, smul_eq_mul]
  ring

lemma hor_iff : horizontal Z ↔ E (left Z) = E (right Z) := by
  have h := icross Z Z
  rw [dot_E, dot_E, crossX, star_dotProduct (asSpin Z.2), Complex.star_def] at h
  replace h := congrArg Complex.re h
  unfold horizontal
  generalize star (asSpin Z.1) ⬝ᵥ asSpin Z.2 = z at h ⊢
  simp at h
  constructor <;> intro h' <;> rarith [h, h']

lemma parallelogram : E (v + w) + E (v - w) = 2 * (E v + E w) := by
  apply Complex.ofReal_injective
  push_cast
  simp only [← dot_E, star_add, star_sub, add_dotProduct, sub_dotProduct, dotProduct_add,
    dotProduct_sub]
  ring

lemma E_sum : E (left Z) + E (right Z) = 2 * rtEnergy Z := by
  rw [left, right, asP, uE, uE', E_smul, E_smul, ← mul_add, parallelogram, E_smul,
    Complex.norm_I, E_asSpin, E_asSpin, rtEnergy, norm_inv, Complex.norm_ofNat]
  rarith

lemma energy_pos_iff : 0 < rtEnergy Z ↔ Z ≠ 0 := by
  rw [rtEnergy, ← rad_sq, ← rad_sq]
  constructor
  · rintro h rfl
    simp at h
  · intro h
    by_cases hx : Z.1 = 0
    · have hy := rad_pos_iff.mpr (show Z.2 ≠ 0 from fun h' => h (Prod.ext hx h'))
      positivity
    · have hx' := rad_pos_iff.mpr hx
      positivity

lemma mom_N : momentum Z = N (left Z) := rfl

variable {Z W} {p p' : Ray.Point} {t : ℝ}

lemma hor_E (h : horizontal Z) :
    E (left Z) = rtEnergy Z ∧ E (right Z) = rtEnergy Z := by
  rw [hor_iff] at h
  constructor <;> rarith [h, E_sum Z]

lemma sync (h : OnRay Z t p) :
    qmat p.1.1 *ᵥ right Z = cis (-t) • left Z := by
  rw [h.sync, mulVec_smul, mulVec_mulVec, uQ', one_mulVec, exp_neg]

lemma sync_of {a : S3} (h : qmat a.1 *ᵥ right Z = cis (-t) • left Z) :
    right Z = Complex.exp (-I * t) • ((qmat a.1)ᴴ *ᵥ left Z) := by
  rw [exp_neg, ← mulVec_smul, ← h, mulVec_mulVec, uQ, one_mulVec]

lemma hor (h : OnRay Z t p) : horizontal Z := by
  rw [hor_iff, h.sync, exp_neg, E_cis, uE']

lemma left_E (h : OnRay Z t p) : E (left Z) = rtEnergy Z := (hor_E (hor h)).1

lemma energy (h : OnRay Z t p) : rad p.2 = rtEnergy Z := by
  rw [← h.mom, mom_N, rad_N, left_E h]

lemma numerator (h : OnRay Z t p) : posNum Z t = rtEnergy Z • p.1.1 := by
  rw [posNum, exp_neg, ← sync h, col_mulQ, mulQ_assoc, mul_conj, dot_colQ, (hor_E (hor h)).2,
    mulQ_smul, mulQ_one]

lemma rad_posNum (h : horizontal Z) (t : ℝ) : rad (posNum Z t) = rtEnergy Z := by
  rw [rad, posNum, dot_mulQ, dot_colQ, dot_conjQ, dot_colQ, exp_neg, E_cis, (hor_iff _).mp h,
    ← sq, Real.sqrt_sq (E_nonneg _), (hor_E h).2]

lemma incidence : OnRay Z t p ↔ Valid Z ∧ ray Z t = p := by
  constructor
  · intro h
    have hpos : 0 < rtEnergy Z := by rw [← energy h]; exact rad_pos_iff.mpr h.ne
    refine ⟨⟨hor h, (energy_pos_iff _).mp hpos⟩, ?_⟩
    rw [ray, numerator h, sph.toSph_smul hpos, h.mom]
    exact Prod.ext (sph.toSph_incl p.1) rfl
  · rintro ⟨⟨h, hZ⟩, rfl⟩
    have hpos : 0 < rtEnergy Z := (energy_pos_iff _).mpr hZ
    refine ⟨rfl, sync_of (col_inj ?_), rad_pos_iff.mp ?_⟩
    · have he : rtEnergy Z • (ray Z t).1.1 = posNum Z t := by
        rw [← rad_posNum h t]
        exact sph.rad_smul_incl_toSph _
      apply smul_right_injective _ hpos.ne'
      beta_reduce
      rw [col_mulQ, ← smul_mulQ, he, posNum, exp_neg, mulQ_assoc, conj_mul, dot_colQ,
        (hor_E h).2, mulQ_smul, mulQ_one]
    · change 0 < rad (momentum Z)
      rw [mom_N, rad_N, (hor_E h).1]
      exact hpos

lemma onto_pair : ∃ Z, left Z = v ∧ right Z = w := by
  let x := Pᴴ *ᵥ v
  let y := P *ᵥ w
  refine ⟨(asReal (x+y), asReal (-I • (x-y))), ?_, ?_⟩
  · rw [left, asSpin_asReal, asSpin_asReal, smul_smul, mul_neg, Complex.I_mul_I,
      neg_neg, one_smul, add_add_sub_cancel, ← two_smul ℂ, inv_smul_smul₀ (by norm_num)]
    dsimp [x]
    rw [asP, mulVec_mulVec, uQ', one_mulVec]
  · rw [right, asSpin_asReal, asSpin_asReal, smul_smul, mul_neg, Complex.I_mul_I,
      neg_neg, one_smul, sub_eq_add_neg, neg_sub, add_comm x, add_add_sub_cancel,
      ← two_smul ℂ, inv_smul_smul₀ (by norm_num)]
    dsimp [y]
    rw [asP, mulVec_mulVec, uQ, one_mulVec]

lemma onto (t : ℝ) (hp : p.2 ≠ 0) : ∃ Z, OnRay Z t p := by
  obtain ⟨v, hv⟩ := onto_N p.2
  obtain ⟨Z, hl, hr⟩ := onto_pair v (cis (-t) • ((qmat p.1.1)ᴴ *ᵥ v))
  exact ⟨Z, by rw [mom_N, hl, hv], by rw [exp_neg, hl, hr], hp⟩

/-! ## Symmetries -/

lemma scale (c : ℂ) (h : asSpin W.1 = c • asSpin Z.1) (h' : asSpin W.2 = c • asSpin Z.2) :
    left W = c • left Z ∧ right W = c • right Z := by
  rw [left, left, right, right, h, h', smul_comm I c, ← smul_add, ← smul_sub]
  constructor <;> rw [smul_comm _ c, mulVec_smul]

lemma scaling (h : OnRay Z t p) {c : ℂ} (hc : c ≠ 0)
    (h' : left W = c • left Z ∧ right W = c • right Z) :
    OnRay W t (p.1, ‖c‖ ^ 2 • p.2) :=
  ⟨by rw [mom_N, h'.1, N_smul, ← mom_N, h.mom],
    by rw [h'.1, h'.2, mulVec_smul, smul_comm _ c, h.sync],
    smul_ne_zero (pow_ne_zero _ (norm_ne_zero_iff.mpr hc)) h.ne⟩

lemma asSpin_csmul (c : ℝ) (x : V 4) : asSpin (c • x) = (c : ℂ) • asSpin x := by
  rw [asSpin_smul]
  exact (IsScalarTower.algebraMap_smul ℂ c (asSpin x)).symm

lemma on_smul (h : OnRay Z t p) {c : ℝ} (hc : c ≠ 0) :
    OnRay (c • Z) t (p.1, c ^ 2 • p.2) := by
  rw [← norm_cast_sq]
  exact scaling h (by exact_mod_cast hc) (scale _ (asSpin_csmul ..) (asSpin_csmul ..))

lemma scales_phase (s : ℝ) (Z : Tw) :
    left (rtPhase s Z) = cis s • left Z ∧ right (rtPhase s Z) = cis s • right Z :=
  scale _ (asSpin_phase ..) (asSpin_phase ..)

lemma on_phase (h : OnRay Z t p) (s : ℝ) : OnRay (rtPhase s Z) t p := by
  simpa only [norm_cis, one_pow, one_smul] using
    scaling h (show cis s ≠ 0 from Complex.exp_ne_zero _) (scales_phase s Z)

lemma asSpin_sub (x y : V 4) : asSpin (x-y) = asSpin x - asSpin y := map_sub asSpinCLE x y

lemma asSpin_zero : asSpin 0 = 0 := map_zero asSpinCLE

lemma cis_def (s : ℝ) : cis s = ↑(Real.cos s) + ↑(Real.sin s) * I := by
  rw [cis, mul_comm, Complex.exp_mul_I, Complex.ofReal_cos, Complex.ofReal_sin]

lemma cis_neg_def (s : ℝ) : cis (-s) = ↑(Real.cos s) - ↑(Real.sin s) * I := by
  rw [cis_def, Real.cos_neg, Real.sin_neg, Complex.ofReal_neg, neg_mul, sub_eq_add_neg]

lemma left_rot (s : ℝ) (Z : Tw) : left (rtRot s Z) = cis (s/2) • left Z := by
  rw [left, left, ← mulVec_smul, smul_comm (cis _), rtRot]
  congr 2
  rw [asSpin_sub, asSpin_add, asSpin_csmul, asSpin_csmul, asSpin_csmul, asSpin_csmul,
    cis_def, add_smul, smul_add (_ * I), smul_smul (_ * I), mul_assoc, Complex.I_mul_I]
  module

lemma right_rot (s : ℝ) (Z : Tw) : right (rtRot s Z) = cis (-(s/2)) • right Z := by
  rw [right, right, ← mulVec_smul, smul_comm (cis _), rtRot]
  congr 2
  rw [asSpin_sub, asSpin_add, asSpin_csmul, asSpin_csmul, asSpin_csmul, asSpin_csmul,
    cis_neg_def, sub_smul, smul_sub (_ * I), smul_smul (_ * I), mul_assoc, Complex.I_mul_I]
  module

lemma on_rot (h : OnRay Z t p) (s : ℝ) : OnRay (rtRot s Z) (t+s) p := by
  refine ⟨by rw [mom_N, left_rot, N_cis, ← mom_N, h.mom], ?_, h.ne⟩
  rw [right_rot, left_rot, h.sync, exp_neg, exp_neg, mulVec_smul, smul_smul, smul_smul,
    ← cis_add, ← cis_add, show -(s/2) + -t = -(t+s) + s/2 by rarith]

-- Reflection uses the quaternionic structure on spinors.

def sharp (v : CV 2) : CV 2 := eps *ᵥ star v

lemma sharp_smul (c : ℂ) : sharp (c • v) = conj c • sharp v := by
  rw [sharp, star_smul, mulVec_smul, sharp, Complex.star_def]

lemma sharp_qmat : sharp (qmat q *ᵥ v) = qmat q *ᵥ sharp v := by
  rw [sharp, star_mulVec, ← mulVec_transpose]
  change eps *ᵥ ((qmat q).map conj *ᵥ star v) = _
  rw [conj_qmat, mulVec_mulVec, ← mul_assoc, ← mul_assoc, eps_mul_eps, transpose_eps,
    neg_mul, mul_neg, neg_mul, neg_neg, one_mul, sharp, mulVec_mulVec]

lemma sharp_adj : sharp ((qmat q)ᴴ *ᵥ v) = (qmat q)ᴴ *ᵥ sharp v := by
  rw [← qmat_conjQ, sharp_qmat]

lemma N_sharp : N (sharp v) = -N v := by
  rw [sharp, eps_mulVec, N, N, ← smul_neg]
  congr 1
  apply ext3 <;> simp [space, nullVec] <;> rarith

lemma left_flip (Z : Tw) : left (rtFlip Z) = sharp (right Z) := by
  rw [left, rtFlip, asSpin_flip, asSpin_flip, right, asP, sharp_adj, sharp, star_smul,
    star_sub, star_smul, Complex.star_def, Complex.conj_I,
    neg_smul, sub_neg_eq_add, map_inv₀, map_ofNat,
    mulVec_mulVec, ← P_sq, asP, ← mul_assoc, uQ, one_mul]

lemma right_flip (Z : Tw) : right (rtFlip Z) = -sharp (left Z) := by
  rw [right, rtFlip, asSpin_flip, asSpin_flip, left, asP, sharp_qmat, sharp, star_smul,
    star_add, star_smul, Complex.star_def, Complex.conj_I,
    neg_smul, ← sub_eq_add_neg, map_inv₀, map_ofNat, mulVec_mulVec, ← neg_mulVec, ← mul_neg,
    ← P_adj_sq, asP, ← mul_assoc, uQ', one_mul]

lemma on_mirror (h : OnRay Z t p) : OnRay (rtFlip Z) t (rMirror p) := by
  rw [rMirror, neg_mulVec]
  refine ⟨?_, sync_of ?_, rad_pos_iff.mp ?_⟩
  · rw [mom_N, left_flip, N_sharp, h.sync, exp_neg, N_cis, ← qmat_conjQ, ← S3.val_inv,
      rotate_N, ← mom_N, h.mom]
  · change qmat (-p.1⁻¹.1) *ᵥ _ = _
    rw [S3.val_inv, qmat_neg, qmat_conjQ, right_flip, neg_mulVec, mulVec_neg, neg_neg, left_flip,
      h.sync, exp_neg, sharp_smul, sharp_adj, smul_smul, conj_cis, ← cis_add,
      add_neg_cancel, cis_zero, one_smul]
  · change 0 < rad (-_)
    rw [rad_neg, S3.rotate_rad]
    exact rad_pos_iff.mpr h.ne

/-! ## Ray shift -/

lemma polar_eig (u : S2) (s : ℝ) (he : psigma u.1 *ᵥ v = v) :
    qmat (S3.polar s u).1 *ᵥ v = cis (-s) • v := by
  change qmat (packQ _ _) *ᵥ v = _
  rw [qmat, reQ_packQ, imQ_packQ, psigma_smul, sub_mulVec, smul_mulVec, one_mulVec, smul_mulVec,
    smul_mulVec, he, cis_neg_def, sub_smul, smul_smul, mul_comm I]

lemma on_shift (h : OnRay Z t p) (s : ℝ) : OnRay Z (t+s) (rRound s p) := by
  have he : psigma (sph.toSph p.2).1 *ᵥ left Z = left Z := by
    apply smul_right_injective _ (Complex.ofReal_ne_zero.mpr (rad_pos_iff.mpr h.ne).ne')
    have hr : rad p.2 • (sph.toSph p.2).1 = p.2 := sph.rad_smul_incl_toSph _
    beta_reduce
    rw [← smul_mulVec, ← psigma_smul, hr, energy h, ← h.mom, mom_N, eig_N, left_E h]
  refine ⟨h.mom, sync_of ?_, h.ne⟩
  rw [rRound, S3.val_mul, qmat_mulQ, ← mulVec_mulVec, sync h, mulVec_smul,
    polar_eig _ _ _ he, smul_smul, ← cis_add, neg_add]

lemma flow_shift [Ray.FlowTheory] (h : OnRay Z t p) (b : ℝ) :
    OnRay Z b (Ray.flow Ray.empty .pos t b p) := by
  have hs := on_shift h (b-t)
  have hd : dir p.2 = (sph.toSph p.2).1 := (sph.incl_toSph h.ne).symm
  rw [add_sub_cancel, rRound, ← Ray.exp_polar] at hs
  rw [Ray.flow_empty _ _ _ h.ne, show Sense.pos.val = 1 from rfl, one_smul, hd]
  exact hs

/-! ## Beam and cross pairing -/

lemma sync_dot (h : OnRay Z t p) :
    cis (-t) * (star (right Z) ⬝ᵥ v) = star (left Z) ⬝ᵥ qmat p.1.1 *ᵥ v := by
  rw [h.sync, exp_neg, star_smul, smul_dotProduct, star_mulVec, conjTranspose_conjTranspose,
    ← dotProduct_mulVec, Complex.star_def, conj_cis, smul_eq_mul, ← mul_assoc, ← cis_add,
    add_neg_cancel, cis_zero, one_mul]

lemma beam (h : OnRay Z t p) (y : V 4) :
    Complex.exp (-I * t) * (star (right Z) ⬝ᵥ ((qmat y)ᴴ *ᵥ left Z)) =
      ⟨rtEnergy Z * (p.1.1 ⬝ᵥ y), -(p.2 ⬝ᵥ imQ (mulQ p.1.1 (conjQ y)))⟩ := by
  rw [exp_neg, sync_dot _ h, mulVec_mulVec, ← qmat_conjQ, ← qmat_mulQ, qmat, re_mulQ_conj,
    sub_mulVec, smul_mulVec, one_mulVec, smul_mulVec, dotProduct_sub, dotProduct_smul, dot_E,
    dotProduct_smul, dot_sigma, ← mom_N, h.mom, left_E h, smul_eq_mul, smul_eq_mul,
    ← Complex.ofReal_mul, mul_comm _ (rtEnergy Z), dotProduct_comm p.2]
  exact Complex.ext (by simp only [Complex.sub_re, Complex.ofReal_re, Complex.mul_re,
    Complex.I_re, Complex.ofReal_im, zero_mul, mul_zero, sub_zero])
    (by simp only [Complex.sub_im, Complex.ofReal_im, Complex.mul_im, Complex.I_im,
      Complex.ofReal_re, mul_zero, one_mul, zero_add, zero_sub])

lemma qmat_sub (x y : V 4) : qmat (x-y) = qmat x - qmat y := by
  rw [sub_eq_add_neg, qmat_add, qmat_neg, ← sub_eq_add_neg]

lemma boundX (h : OnRay Z t p) (h' : OnRay W t p') :
    ‖crossX Z W‖ ^ 2 ≤ rtEnergy Z * rtEnergy W * rad (p.1.1 - p'.1.1)^2 := by
  have hx : cis (-t) * -(I * crossX Z W) =
      star (left Z) ⬝ᵥ qmat (p.1.1 - p'.1.1) *ᵥ right W := by
    rw [← icross, neg_sub, mul_sub, sync_dot _ h, qmat_sub, sub_mulVec, sync h', dotProduct_sub,
      dotProduct_smul, smul_eq_mul]
  have hb := dot_bound (left Z) (qmat (p.1.1 - p'.1.1) *ᵥ right W)
  rw [← hx, norm_mul, norm_neg, norm_mul, norm_cis, Complex.norm_I, one_mul, one_mul,
    left_E h, E_qmat, (hor_E (hor h')).2, ← rad_sq] at hb
  exact hb.trans_eq (by ac_rfl)

lemma crossY_flip (Z W : Tw) : crossY Z W = conj (crossX Z (rtFlip W)) := by
  rw [crossY, crossX, rtFlip, asSpin_flip, asSpin_flip, map_div₀, map_ofNat, map_sub]
  simp only [dotProduct, Pi.star_apply, Complex.star_def, map_sum, map_mul, starRingEnd_self_apply]

lemma energy_flip (Z : Tw) : rtEnergy (rtFlip Z) = rtEnergy Z := by
  rw [rtEnergy, rtFlip, dot_flip, dot_flip, rtEnergy]

lemma boundY (h : OnRay Z t p) (h' : OnRay W t p') :
    ‖crossY Z W‖ ^ 2 ≤ rtEnergy Z * rtEnergy W * rad (p.1.1 - (S3.mirror p'.1).1)^2 := by
  rw [crossY_flip, Complex.norm_conj, ← energy_flip W]
  have hb := boundX h (on_mirror h')
  unfold rMirror at hb
  exact hb

/-! ## Quantitative phase uniqueness -/

lemma align :
    ∃ s : ℝ, |s| ≤ Real.pi ∧ E (w - cis s • v) ≤ rad (N w - N v) := by
  let d := star v ⬝ᵥ w
  let s := d.arg
  let v' := cis s • v
  refine ⟨s, Complex.abs_arg_le_pi d, ?_⟩
  have hd : star v' ⬝ᵥ w = (‖d‖ : ℂ) := by
    have h : d = cis s * (‖d‖ : ℂ) := by
      rw [cis, mul_comm I, mul_comm (Complex.exp _)]
      exact (Complex.norm_mul_exp_arg_mul_I d).symm
    rw [star_smul, smul_dotProduct, Complex.star_def, conj_cis, smul_eq_mul]
    exact (congrArg (cis (-s) * ·) h).trans (by
      rw [← mul_assoc, ← cis_add, neg_add_cancel, cis_zero, one_mul])
  have he : E (w - v') = E w + E v - 2 * ‖d‖ := by
    apply Complex.ofReal_injective
    rw [← dot_E, star_sub, sub_dotProduct, dotProduct_sub, dotProduct_sub,
      star_dotProduct w v', hd, Complex.star_def, Complex.conj_ofReal, dot_E, dot_E, E_cis]
    push_cast
    ring
  have hr : rad (N w - N v) ^ 2 = (E w + E v)^2 - (2 * ‖d‖)^2 := by
    rw [rad_sq, sub_dotProduct, dotProduct_sub, dotProduct_sub, dot_N, dot_N,
      dotProduct_comm (N v), dot_hopf]
    dsimp only [d]
    rarith
  rw [he, sub_le_iff_le_add]
  apply le_of_sq_le_sq _ (add_nonneg (rad_nonneg _) (by positivity))
  rarith [hr, (rad_nonneg (N w - N v)) * (norm_nonneg d)]

lemma left_sub (Z W : Tw) : left (Z-W) = left Z - left W := by
  rw [left, left, left, Prod.fst_sub, Prod.snd_sub, asSpin_sub, asSpin_sub,
    ← mulVec_sub, ← smul_sub, smul_sub I, add_sub_add_comm]

lemma right_sub (Z W : Tw) : right (Z-W) = right Z - right W := by
  rw [right, right, right, Prod.fst_sub, Prod.snd_sub, asSpin_sub, asSpin_sub,
    ← mulVec_sub, ← smul_sub, smul_sub I, sub_sub_sub_comm]

lemma E_add : E (v+w) ≤ 2 * (E v + E w) :=
  (le_add_of_nonneg_right (E_nonneg _)).trans_eq (parallelogram v w)

lemma bound_right (h : OnRay Z t p) (h' : OnRay W t p') :
    E (right W - right Z) ≤ 2 * (E (left W - left Z) +
      rad (p'.1.1 - p.1.1)^2 * E (left Z)) := by
  rw [h.sync, h'.sync, ← smul_sub, exp_neg, E_cis,
    ← sub_add_sub_cancel _ ((qmat p'.1.1)ᴴ *ᵥ left Z),
    ← mulVec_sub, ← sub_mulVec, ← conjTranspose_sub, ← qmat_sub]
  apply (E_add _ _).trans_eq
  rw [uE', ← qmat_conjQ, E_qmat, dot_conjQ, rad_sq]

lemma fiber (h : OnRay Z t p) (h' : OnRay W t p') :
    ∃ s : ℝ, |s| ≤ Real.pi ∧ rtEnergy (W - rtPhase s Z) ≤
      2 * rad (p'.2 - p.2) + rtEnergy Z * rad (p'.1.1 - p.1.1)^2 := by
  obtain ⟨s, hs, he⟩ := align (left Z) (left W)
  rw [← (scales_phase s Z).1, ← mom_N, ← mom_N, h.mom, h'.mom] at he
  have hb := bound_right (on_phase h s) h'
  rw [left_E (on_phase h s), ← energy (on_phase h s), energy h] at hb
  have ha := E_sum (W - rtPhase s Z)
  rw [left_sub, right_sub] at ha
  exact ⟨s, hs, by rarith [he, hb, ha, rad_nonneg (p'.2 - p.2)]⟩

lemma unique (h : OnRay Z t p) (h' : OnRay W t p) : ∃ s : ℝ, W = rtPhase s Z := by
  obtain ⟨s, -, he⟩ := fiber h h'
  have he' : rtEnergy (W - rtPhase s Z) ≤ 0 := by simpa using he
  rw [← not_lt, energy_pos_iff, not_ne_iff, sub_eq_zero] at he'
  exact ⟨s, he'⟩

/-! ## Stereographic chart -/

variable (x : V 3)

lemma conj_pack : conjQ (packQ x 1) = packQ (-x) 1 := by
  rw [conjQ, imQ_packQ, reQ_packQ]

lemma dot_pack : packQ x 1 ⬝ᵥ packQ x 1 = 1 + x ⬝ᵥ x := by
  rw [dot_packQ, one_mul, add_comm]

lemma chart_N :
    (rChart x (N v)).2 = N (qmat (packQ x 1) *ᵥ v) := by
  rw [rChart, ← conj_pack, ← N_qmat, imQ_packQ]

lemma rad_chart (u : V 3) : rad (rChart x u).2 = (1 + x ⬝ᵥ x) * rad u := by
  obtain ⟨v,rfl⟩ := onto_N u
  rw [chart_N, rad_N, E_qmat, dot_pack, rad_N]

lemma chart_square :
    (1 + x ⬝ᵥ x) • ((sph.stereo true).symm x).1 = mulQ (packQ x 1) (packQ x 1) := by
  have h : (1 + x ⬝ᵥ x) * sph.factor x = 2 :=
    mul_div_cancel₀ _ (sph.one_add_dot_pos x).ne'
  rw [sph.val_stereo_symm]
  apply Qext
  · rw [mulQ_im, imQ_packQ, reQ_packQ, cross3_self, add_zero, one_smul]
    funext i
    rw [imQ, Pi.smul_apply, sph.param_castSucc, smul_eq_mul, ← mul_assoc, h, two_mul]
    rfl
  · rw [mulQ_re, imQ_packQ, reQ_packQ]
    change (1 + x ⬝ᵥ x) * sph.param true x (Fin.last 3) = _
    rw [sph.param_last, show sph.sign true = 1 from rfl]
    rarith [h]

lemma chart_cancel :
    mulQ ((sph.stereo true).symm x).1 (conjQ (packQ x 1)) = packQ x 1 := by
  apply smul_right_injective _ (sph.one_add_dot_pos x).ne'
  beta_reduce
  rw [← smul_mulQ, chart_square, mulQ_assoc, mul_conj, dot_pack, mulQ_smul, mulQ_one]

lemma on_chart (hv : 0 < E v)
    (hl : left Z = qmat (packQ x 1) *ᵥ v)
    (hr : right Z = (qmat (packQ x 1))ᴴ *ᵥ v) : OnRay Z 0 (rChart x (N v)) := by
  refine ⟨by rw [mom_N, hl, chart_N], sync_of ?_, rad_pos_iff.mp ?_⟩
  · rw [hl, hr, rChart, mulVec_mulVec, ← qmat_conjQ, ← qmat_mulQ, chart_cancel, neg_zero,
      cis_zero, one_smul]
  · rw [rad_chart, rad_N]
    exact mul_pos (sph.one_add_dot_pos x) hv

lemma spin_sigma (z : V 4) : asSpin (rSigma x z) = psigma x *ᵥ asSpin z :=
  asSpin_asReal _

lemma wall_left (Z : Tw) :
    left (rtWall Z) = (2 : ℂ)⁻¹ • (asSpin Z.1 + I • asSpin Z.2) := by
  rw [left, mulVec_smul]
  congr 1
  suffices asSpin (rtWall Z).1 + I • asSpin (rtWall Z).2 =
      Pᴴ *ᵥ (asSpin Z.1 + I • asSpin Z.2) by rw [this, asP, mulVec_mulVec, uQ', one_mulVec]
  rw [P_adj, smul_mulVec, rtWall, Prod.smul_fst, Prod.smul_snd, asSpin_smul, asSpin_smul,
    smul_comm I, ← smul_add, asSpin_add, asSpin_sub, spin_sigma, spin_sigma]
  congr 1
  rw [e3, sub_mulVec, one_mulVec, smul_mulVec, mulVec_add, mulVec_smul, smul_add, smul_smul,
    Complex.I_mul_I, neg_one_smul, smul_sub]
  abel

lemma wall_right (Z : Tw) :
    right (rtWall Z) = (2 : ℂ)⁻¹ • (asSpin Z.1 - I • asSpin Z.2) := by
  rw [right, mulVec_smul]
  congr 1
  suffices asSpin (rtWall Z).1 - I • asSpin (rtWall Z).2 =
      P *ᵥ (asSpin Z.1 - I • asSpin Z.2) by rw [this, asP, mulVec_mulVec, uQ, one_mulVec]
  rw [P_def, smul_mulVec, rtWall, Prod.smul_fst, Prod.smul_snd, asSpin_smul, asSpin_smul,
    smul_comm I, ← smul_sub, asSpin_add, asSpin_sub, spin_sigma, spin_sigma]
  congr 1
  rw [e3, add_mulVec, one_mulVec, smul_mulVec, mulVec_sub, mulVec_smul, smul_sub, smul_sub,
    smul_smul, Complex.I_mul_I, neg_one_smul]
  abel

def sigmaL : V 4 →ₗ[ℝ] V 4 where
  toFun := rSigma x
  map_add' v w := asSpinCLE.injective (by
    change asSpin _ = asSpin _
    rw [asSpin_add, spin_sigma, spin_sigma, spin_sigma, asSpin_add, mulVec_add])
  map_smul' r v := asSpinCLE.injective (by
    change asSpin _ = asSpin (r • _)
    rw [asSpin_csmul, spin_sigma, spin_sigma, asSpin_csmul, mulVec_smul])

lemma wall_sigmaL (Z : Tw) :
    rtWall Z = (Real.sqrt 2)⁻¹ • (Z.1 + sigmaL e3 Z.2, Z.2 - sigmaL e3 Z.1) := rfl

lemma wall_rot (t : ℝ) (Z : Tw) :
    rtWall (rtRot t Z) = rtRot t (rtWall Z) := by
  rw [wall_sigmaL, rtRot, rtRot, wall_sigmaL]
  simp only [map_add, map_sub, map_smul, Prod.smul_mk, Prod.mk.injEq]
  constructor <;> module

lemma rad_null (z : V 4) :
    rad (space (nullVec (asSpin z))) = (z ⬝ᵥ z) / 2 := by
  have h := rad_N (asSpin z)
  rw [N, rad_smul, E_asSpin, abs_of_pos (by norm_num : (0:ℝ) < 2)] at h
  rarith [h]

def halfSpin (z : V 4) := (2 : ℂ)⁻¹ • asSpin z

lemma quarter_norm : ‖(2 : ℂ)⁻¹‖ ^ 2 = 1 / 4 := by norm_num

lemma half_N (z : V 4) :
    N (halfSpin z) = ((z ⬝ᵥ z)/4) • (sph.toSph (space (nullVec (asSpin z)))).1 := by
  rw [halfSpin, N_smul, quarter_norm, N]
  nth_rw 1 [← sph.rad_smul_incl_toSph (space _)]
  rw [rad_null, smul_smul, smul_smul, show (1/4 * 2 : ℝ) * ((z ⬝ᵥ z)/2) = _ / 4 by ring]
  rfl

lemma half_E (z : V 4) : E (halfSpin z) = (z ⬝ᵥ z)/4 := by
  rw [halfSpin, E_smul, quarter_norm, E_asSpin]
  rarith

lemma on_loc (t u : ℝ) {z : V 4} (hz : z ≠ 0) (x : V 3) :
    OnRay (rtLoc t u (z, (2 : ℝ)⁻¹ • rSigma x z)) t
      (rChart ((-u/2) • x)
        (((z ⬝ᵥ z)/4) • (sph.toSph (space (nullVec (asSpin z)))).1)) := by
  rw [rtLoc, wall_rot, ← half_N]
  nth_rw 2 [← zero_add t]
  have h :
      asSpin (u • (2 : ℝ)⁻¹ • rSigma x z) = -(psigma ((-u/2) • x) *ᵥ asSpin z) := by
    rw [smul_smul, asSpin_csmul, spin_sigma, psigma_smul, smul_mulVec, neg_div,
      Complex.ofReal_neg, neg_smul, neg_neg, div_eq_mul_inv]
  apply on_rot
  apply on_chart
  · rw [half_E, ← rad_sq]
    exact div_pos (pow_pos (rad_pos_iff.mpr hz) _) (by norm_num)
  · rw [wall_left, h, halfSpin, mulVec_smul, qmat, imQ_packQ, reQ_packQ, Complex.ofReal_one,
      one_smul, sub_mulVec, one_mulVec, smul_mulVec, smul_neg, sub_eq_add_neg]
  · rw [wall_right, h, halfSpin, mulVec_smul, qmat, imQ_packQ, reQ_packQ, Complex.ofReal_one,
      one_smul, conjTranspose_sub, conjTranspose_one, conjTranspose_smul,
      Complex.star_def, Complex.conj_I, psigma_conjTranspose, sub_mulVec, one_mulVec,
      smul_mulVec, neg_smul, smul_neg]

/-! ## Apex rays -/

variable {z : V 4}

lemma left_base (z : V 4) : left (z, 0) = P *ᵥ halfSpin z := by
  rw [left, asSpin_zero, smul_zero, add_zero, halfSpin]

def apex (z : V 4) : Ray.Point := (kAxis⁻¹, momentum (z, 0))

lemma on_apex (hz : z ≠ 0) : OnRay (z, 0) 0 (apex z) := by
  have h : OnRay (z, 0) 0 (ray (z, 0) 0) := incidence.mpr ⟨valid_left hz, rfl⟩
  refine ⟨rfl, sync_of ?_, h.ne⟩
  rw [neg_zero, cis_zero, one_smul, right, asSpin_zero, smul_zero, sub_zero, left_base,
    apex, ← quarter_sq, S3.val_mul, qmat_mulQ, asP, mulVec_mulVec, mul_assoc, uQ', mul_one,
    halfSpin]

lemma apex_eq (hz : z ≠ 0) : ray (z, 0) 0 = apex z := (incidence.mp (on_apex hz)).2

lemma shot (hz : z ≠ 0) (t : ℝ) : ray (z, 0) t = rRound t (apex z) := by
  simpa only [zero_add] using (incidence.mp (on_shift (on_apex hz) t)).2

lemma ray_right (hz : z ≠ 0) (t : ℝ) :
    ray (0, z) t = ray (z, 0) (t-Real.pi) := by
  have h := (incidence.mp (on_rot (t := t-Real.pi)
    (incidence.mpr ⟨valid_left hz, rfl⟩) Real.pi)).2
  simpa [rtRot] using h

lemma k_inv_val : kAxis⁻¹.1 = packQ (-e3) 0 := by
  rw [S3.val_inv, conjQ, kAxis, imQ_packQ, reQ_packQ]

lemma apex_left (hz : z ≠ 0) :
    (ray (z, 0) 0).1.1 = arr4 0 0 (-1) 0 := by
  rw [apex_eq hz, apex, k_inv_val]
  simp [packQ, e3]

lemma apex_right (hz : z ≠ 0) :
    (ray (0, z) 0).1.1 = arr4 0 0 1 0 := by
  rw [ray_right hz, shot hz, rRound, S3.val_mul]
  have h (u : S2) : (S3.polar (0-Real.pi) u).1 = -oneQ := by
    change packQ _ _ = -packQ 0 1
    rw [← packQ_neg]
    simp
  rw [h, neg_mulQ, one_mulQ, apex, k_inv_val, ← packQ_neg, neg_neg, neg_zero]
  simp [packQ, e3]

lemma quarter_fixed : S3.rotate quarter *ᵥ e3 = e3 := by
  have hk : quarter * kAxis * quarter⁻¹ = kAxis := by
    rw [← inv_inv kAxis, ← quarter_sq]
    group
  rw [S3.rotate_mulVec, S3.adj]
  change imQ (quarter * kAxis * quarter⁻¹).1 = e3
  rw [hk, kAxis, imQ_packQ]

lemma apex_dir (hz : z ≠ 0) :
    (sph.toSph (apex z).2).1 ⬝ᵥ e3 = 2 * nullVec (asSpin z) 3 / (z ⬝ᵥ z) := by
  have h : rad (apex z).2 = (z ⬝ᵥ z) / 4 := by
    rw [apex, mom_N, rad_N, left_base, asP, uE, half_E]
  have hd : (apex z).2 ⬝ᵥ e3 = nullVec (asSpin z) 3 / 2 := by
    rw [apex, mom_N, left_base, asP, rotate_N, ← quarter_fixed, S3.rotate_dot, halfSpin,
      N_smul, quarter_norm, N, smul_dotProduct, smul_dotProduct, e3, dotProduct_single,
      mul_one, smul_eq_mul, smul_eq_mul]
    change _ * (_ * nullVec (asSpin z) 3) = _
    rarith
  have hr : rad (apex z).2 • (sph.toSph (apex z).2).1 = (apex z).2 :=
    sph.rad_smul_incl_toSph _
  rw [← hr, smul_dotProduct, h, smul_eq_mul] at hd
  rw [eq_div_iff (dotProduct_self_eq_zero.not.mpr hz)]
  rarith [hd]

lemma z_left (hz : z ≠ 0) (t : ℝ) :
    S3.z (ray (z, 0) t).1 = 2 * nullVec (asSpin z) 3 / (z ⬝ᵥ z) * Real.sin t := by
  rw [shot hz, rRound, S3.z, S3.val_mul, mulQ_re, show (apex z).1.1 = _ from k_inv_val,
    reQ_packQ, mul_zero, imQ_packQ, dotProduct_neg, sub_neg_eq_add, zero_add]
  change S3.xyz _ ⬝ᵥ _ = _
  rw [S3.xyz_polar, smul_dotProduct, smul_eq_mul, apex_dir hz, mul_comm]

lemma z_right (hz : z ≠ 0) (t : ℝ) :
    S3.z (ray (0, z) t).1 = -(2 * nullVec (asSpin z) 3 / (z ⬝ᵥ z)) * Real.sin t := by
  rw [ray_right hz, z_left hz, Real.sin_sub_pi, mul_neg, neg_mul]

/-! ## Smoothness -/

variable {k : ℕ∞ω}

lemma cd_mv (A : CM 2) : ContDiff ℝ k (A.mulVec) :=
  (A.mulVecLin.restrictScalars ℝ).toContinuousLinearMap.contDiff

lemma cd_left : ContDiff ℝ k left :=
  (cd_mv P).comp (((contDiff_asSpin.comp contDiff_fst).add
    ((contDiff_asSpin.comp contDiff_snd).const_smul I)).const_smul (2 : ℂ)⁻¹)

lemma cd_right : ContDiff ℝ k right :=
  (cd_mv Pᴴ).comp (((contDiff_asSpin.comp contDiff_fst).sub
    ((contDiff_asSpin.comp contDiff_snd).const_smul I)).const_smul (2 : ℂ)⁻¹)

lemma cd_space : ContDiff ℝ k (space : V 4 → V 3) :=
  contDiff_pi.mpr fun i => contDiff_apply _ _ i.succ

lemma cd_momentum : ContDiff ℝ k momentum :=
  (cd_space.comp (contDiff_nullVec.comp cd_left)).const_smul (2 : ℝ)

lemma cd_col : ContDiff ℝ k colQ := by
  have h (i : Fin 2) : ContDiff ℝ k (fun z : CV 2 => z i) := contDiff_apply _ _ i
  apply contDiff_pi.mpr
  intro i
  fin_cases i
  · exact (Complex.imCLM.contDiff.comp (h 0)).neg
  · exact (Complex.imCLM.contDiff.comp (h 1)).neg
  · exact Complex.reCLM.contDiff.comp (h 1)
  · exact Complex.reCLM.contDiff.comp (h 0)

lemma cd_num : ContDiff ℝ k (fun x : Tw × ℝ => posNum x.1 x.2) := by
  have he : ContDiff ℝ k (fun x : Tw × ℝ => Complex.exp (-I * x.2)) :=
    (contDiff_const.mul (Complex.ofRealCLM.contDiff.comp contDiff_snd)).cexp
  let m : V 4 →L[ℝ] V 4 →L[ℝ] V 4 :=
    LinearMap.toContinuousLinearMap <|
    LinearMap.toContinuousLinearMap.toLinearMap.comp <|
    LinearMap.mk₂ ℝ mulQ add_mulQ (fun _ _ _ => smul_mulQ ..) mulQ_add
      (fun _ _ _ => mulQ_smul ..)
  exact (m.contDiff.comp (cd_col.comp (he.smul (cd_left.comp contDiff_fst)))).clm_apply
    (conjQL.toContinuousLinearMap.contDiff.comp (cd_col.comp (cd_right.comp contDiff_fst)))

lemma cd_shot (h : Valid Z) (t : ℝ) :
    ContDiffAt ℝ ∞ (fun x : Tw × ℝ => Ray.pack (ray x.1 x.2)) (Z, t) := by
  have hn : posNum Z t ≠ 0 := by rw [← rad_pos_iff, rad_posNum h.1, energy_pos_iff]; exact h.2
  have hc : ContDiffAt ℝ ∞ (sph.incl ∘ sph.toSph) (posNum Z t) :=
    cdAt_flat_iff.mp ((sph.cd_incl _ _).comp _ (sph.cdAt_toSph hn))
  exact (hc.comp (f := fun x : Tw × ℝ => posNum x.1 x.2) (Z, t) cd_num.contDiffAt).prodMk
    (cd_momentum.comp contDiff_fst).contDiffAt

/-! ## Assembly -/

theorem provide [Ray.FlowTheory] : RaysAPI where
  onRay_iff := incidence
  exists_onRay t _ hp := onto t hp
  unique := unique
  fiber_bound := fiber
  energy := energy
  numerator := numerator
  cd_ray := cd_shot
  phase := on_phase
  smul := on_smul
  mirror := on_mirror
  rot := on_rot
  shift := on_shift
  flow := flow_shift
  onRay_loc := on_loc
  rad_rChart := rad_chart
  rad_null := rad_null
  boundX := boundX
  boundY := boundY
  beam_coord := beam
  z_left := z_left
  z_right := z_right
  apex_left := apex_left
  apex_right := apex_right

end

scoped[OAI.MathematicalPhysics.VacuumCollapse.SmoothBranching.Assembly.Main] attribute [instance] SmoothBranching.ADS.Delay.Inc.provide

end
end

end OAI.MathematicalPhysics.VacuumCollapse.SmoothBranching.ADS.Delay.Inc
