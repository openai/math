module

public import OAI.MathematicalPhysics.VacuumCollapse.SmoothBranching.ADS.CommonEmptyFields

/-!
# Rotations

Algebra and area-preservation of quaternion rotations. Further geometry
conventions: rotational frame on the two-sphere and some elementary
parametrizations. For the cylinder, the mirror matrix and stereo chart.
-/

@[expose] public section

namespace OAI.MathematicalPhysics.VacuumCollapse.SmoothBranching.ADS

set_option autoImplicit false
noncomputable section

open scoped RealArith

open Matrix MeasureTheory
open scoped ContDiff

/-! ### Cross products and quaternion algebra -/

local macro "poly3" : tactic =>
  `(tactic| (simp only [dotProduct, Fin.sum_univ_three, cross3, Pi.add_apply, Pi.sub_apply,
        Pi.smul_apply, smul_eq_mul, Pi.neg_apply, Pi.zero_apply, arr3_0, arr3_1, arr3_2]
    <;> rarith))

section
variable (u v w : V 3)

lemma neg_cross3 : cross3 (-u) v = -cross3 u v := by apply ext3 <;> poly3
lemma cross3_neg : cross3 u (-v) = -cross3 u v := by apply ext3 <;> poly3

lemma add_cross3 : cross3 (u + v) w = cross3 u w + cross3 v w := by apply ext3 <;> poly3
lemma cross3_add : cross3 u (v + w) = cross3 u v + cross3 u w := by apply ext3 <;> poly3

lemma smul_cross3 (r : ℝ) : cross3 (r • u) v = r • cross3 u v := by apply ext3 <;> poly3
lemma cross3_smul (r : ℝ) : cross3 u (r • v) = r • cross3 u v := by apply ext3 <;> poly3

lemma cross3_swap : cross3 u v = -cross3 v u := by apply ext3 <;> poly3
lemma cross3_self : cross3 u u = 0 := by apply ext3 <;> poly3

lemma cross3_cross3 : cross3 u (cross3 v w) = (u ⬝ᵥ w) • v - (u ⬝ᵥ v) • w := by
  apply ext3 <;> poly3

lemma cross3_dot : cross3 u v ⬝ᵥ w = u ⬝ᵥ cross3 v w := by poly3

lemma packQ_add (a b : ℝ) : packQ (u+v) (a+b) = packQ u a + packQ v b := by
  funext i; fin_cases i <;> rfl
lemma packQ_neg (a : ℝ) : packQ (-u) (-a) = -packQ u a := by
  funext i; fin_cases i <;> rfl
lemma packQ_smul (a b : ℝ) : packQ (a • u) (a * b) = a • packQ u b := by
  funext i; fin_cases i <;> rfl

variable (p q s : V 4)

lemma imQ_add : imQ (p+q) = imQ p + imQ q := rfl
lemma imQ_neg : imQ (-p) = -imQ p := rfl
lemma imQ_smul (r : ℝ) : imQ (r • p) = r • imQ p := rfl
lemma reQ_add : reQ (p+q) = reQ p + reQ q := rfl
lemma reQ_neg : reQ (-p) = -reQ p := rfl
lemma reQ_smul (r : ℝ) : reQ (r • p) = r * reQ p := rfl

lemma add_mulQ : mulQ (p+q) s = mulQ p s + mulQ q s := by
  apply Qext
  · rw [imQ_add, mulQ_im, mulQ_im, mulQ_im, reQ_add, imQ_add, add_cross3, add_smul, smul_add]
    abel
  · rw [reQ_add, mulQ_re, mulQ_re, mulQ_re, reQ_add, imQ_add, add_dotProduct]
    rarith

lemma mulQ_add : mulQ p (q+s) = mulQ p q + mulQ p s := by
  apply Qext
  · rw [imQ_add, mulQ_im, mulQ_im, mulQ_im, reQ_add, imQ_add, cross3_add, add_smul, smul_add]
    abel
  · rw [reQ_add, mulQ_re, mulQ_re, mulQ_re, reQ_add, imQ_add, dotProduct_add]
    rarith

lemma smul_mulQ (r : ℝ) : mulQ (r • p) q = r • mulQ p q := by
  apply Qext
  · rw [imQ_smul, mulQ_im, mulQ_im, reQ_smul, imQ_smul, smul_cross3,
      mul_smul, smul_add, smul_add, smul_comm (reQ q) r]
  · rw [reQ_smul, mulQ_re, mulQ_re, reQ_smul, imQ_smul, smul_dotProduct, smul_eq_mul]
    rarith

lemma mulQ_smul (r : ℝ) : mulQ p (r • q) = r • mulQ p q := by
  apply Qext
  · rw [imQ_smul, mulQ_im, mulQ_im, reQ_smul, imQ_smul, cross3_smul,
      mul_smul, smul_add, smul_add, smul_comm (reQ p) r]
  · rw [reQ_smul, mulQ_re, mulQ_re, reQ_smul, imQ_smul, dotProduct_smul, smul_eq_mul]
    rarith

lemma neg_mulQ : mulQ (-p) q = -mulQ p q := by
  simpa only [neg_one_smul] using smul_mulQ p q (-1)

lemma mulQ_neg : mulQ p (-q) = -mulQ p q := by
  simpa only [neg_one_smul] using mulQ_smul p q (-1)

lemma conjQ_add : conjQ (p+q) = conjQ p + conjQ q := by
  rw [conjQ, imQ_add, reQ_add, neg_add, packQ_add]; rfl

lemma conjQ_smul (r : ℝ) : conjQ (r • p) = r • conjQ p := by
  rw [conjQ, imQ_smul, reQ_smul, ← smul_neg, packQ_smul]; rfl

lemma conjQ_neg : conjQ (-p) = -conjQ p := by
  simpa only [neg_one_smul] using conjQ_smul p (-1)

lemma dot_conjQ : conjQ p ⬝ᵥ conjQ q = p ⬝ᵥ q := by
  rw [conjQ, conjQ, dot_packQ, neg_dotProduct, dotProduct_neg, neg_neg, ← dot_Q]

lemma mulQ_re_swap : reQ (mulQ p q) = reQ (mulQ q p) := by
  rw [mulQ_re, mulQ_re, mul_comm, dotProduct_comm]

lemma re_mulQ_conj : reQ (mulQ p (conjQ q)) = p ⬝ᵥ q := by
  rw [mulQ_re, conjQ, reQ_packQ, imQ_packQ, dotProduct_neg, sub_neg_eq_add, dot_Q, add_comm]

lemma dot_mulQ_left : mulQ p q ⬝ᵥ mulQ p s = (p ⬝ᵥ p) * (q ⬝ᵥ s) := by
  have h := dot_mulQ p (q+s)
  rw [mulQ_add, add_dotProduct, add_dotProduct, dotProduct_add, dotProduct_add,
    dotProduct_add, dotProduct_add, dot_mulQ, dot_mulQ, dotProduct_comm s q,
    dotProduct_comm (mulQ p s) (mulQ p q)] at h
  rarith [h]

lemma dot_mulQ_right : mulQ p s ⬝ᵥ mulQ q s = (p ⬝ᵥ q) * (s ⬝ᵥ s) := by
  have h := dot_mulQ (p+q) s
  rw [add_mulQ, add_dotProduct, add_dotProduct, dotProduct_add, dotProduct_add,
    dotProduct_add, dotProduct_add, dot_mulQ, dot_mulQ, dotProduct_comm q p,
    dotProduct_comm (mulQ q s) (mulQ p s)] at h
  rarith [h]

def leftQ (p : V 4) : V 4 →ₗ[ℝ] V 4 where
  toFun := mulQ p
  map_add' := mulQ_add p
  map_smul' r q := mulQ_smul p q r

def rightQ (p : V 4) : V 4 →ₗ[ℝ] V 4 where
  toFun q := mulQ q p
  map_add' _ _ := add_mulQ _ _ p
  map_smul' r q := smul_mulQ q p r

def conjQL : V 4 →ₗ[ℝ] V 4 where
  toFun := conjQ
  map_add' := conjQ_add
  map_smul' r p := conjQ_smul p r

lemma mulQ_mul_pure : mulQ (packQ u 0) (packQ v 0) = packQ (cross3 u v) (-(u ⬝ᵥ v)) := by
  simp only [mulQ, reQ_packQ, imQ_packQ, zero_smul, zero_add, zero_mul, zero_sub]

lemma mulVec_of_cols {m n : ℕ} (L : V m → V n)
    (ha : ∀ x y, L (x+y) = L x + L y) (hs : ∀ (r : ℝ) x, L (r • x) = r • L x) (x : V m) :
    (Matrix.of fun i j => L (Pi.single j 1) i) *ᵥ x = L x := by
  let l : V m →L[ℝ] V n :=
    (show V m →ₗ[ℝ] V n from ⟨⟨L, ha⟩, hs⟩).toContinuousLinearMap
  have he : (Matrix.of fun i j => L (Pi.single j 1) i) = (matCL n m).symm l := by
    ext i j
    exact (matCL_symm_apply l i j).symm
  rw [he]
  exact matCL_symm_mulVec l x

/-! ### Spin group's action by rotations -/

end
namespace S3

variable (a b : S3) (p q : V 4) (u v : V 3)

def adj (a : S3) (p : V 4) : V 4 := mulQ (mulQ a.1 p) a⁻¹.1

/-- The rotation covered by a unit quaternion. -/
def rotate (a : S3) : Mat 3 3 :=
  Matrix.of fun i j => imQ (adj a (packQ (Pi.single j 1) 0)) i

lemma mulQ_inv_left : mulQ a⁻¹.1 a.1 = oneQ :=
  congrArg Subtype.val (inv_mul_cancel a)

lemma mulQ_inv_right : mulQ a.1 a⁻¹.1 = oneQ :=
  congrArg Subtype.val (mul_inv_cancel a)

lemma adj_add : adj a (p+q) = adj a p + adj a q := by
  rw [adj, mulQ_add, add_mulQ]; rfl

lemma adj_smul (r : ℝ) : adj a (r • p) = r • adj a p := by
  rw [adj, mulQ_smul, smul_mulQ]; rfl

lemma adj_re : reQ (adj a p) = reQ p := by
  rw [adj, mulQ_re_swap, ← mulQ_assoc, mulQ_inv_left, one_mulQ]

lemma adj_oneQ : adj a oneQ = oneQ := by rw [adj, mulQ_one, mulQ_inv_right]

lemma adj_dot : adj a p ⬝ᵥ adj a q = p ⬝ᵥ q := by
  rw [adj, adj, dot_mulQ_right, dot_mulQ_left, a.2, a⁻¹.2, one_mul, mul_one]

lemma adj_mulQ : adj a (mulQ p q) = mulQ (adj a p) (adj a q) := by
  unfold adj
  simp only [mulQ_assoc]
  rw [← mulQ_assoc a⁻¹.1, mulQ_inv_left, one_mulQ]

lemma adj_one : adj 1 p = p := by
  rw [adj, inv_one, val_one, one_mulQ, mulQ_one]

lemma adj_mul : adj (a*b) p = adj a (adj b p) := by
  rw [adj, adj, adj, _root_.mul_inv_rev, val_mul, val_mul]
  simp only [mulQ_assoc]

lemma rotate_mulVec : rotate a *ᵥ u = imQ (adj a (packQ u 0)) := by
  apply mulVec_of_cols (fun v => imQ (adj a (packQ v 0)))
  · intro x y
    rw [← imQ_add, ← adj_add, ← packQ_add, add_zero]
  · intro r x
    rw [← imQ_smul, ← adj_smul, ← packQ_smul, mul_zero]

lemma adj_pure : adj a (packQ u 0) = packQ (rotate a *ᵥ u) 0 := by
  apply Qext
  · rw [imQ_packQ, rotate_mulVec]
  · rw [adj_re, reQ_packQ, reQ_packQ]

lemma adj_packQ (r : ℝ) : adj a (packQ u r) = packQ (rotate a *ᵥ u) r := by
  have h (u : V 3) : packQ u r = packQ u 0 + r • oneQ := by
    rw [oneQ, ← packQ_smul, ← packQ_add, smul_zero, add_zero, zero_add, mul_one]
  rw [h, h (rotate a *ᵥ u), adj_add, adj_pure, adj_smul, adj_oneQ]

lemma adj_im : imQ (adj a p) = rotate a *ᵥ imQ p := by
  calc
    _ = imQ (adj a (packQ (imQ p) (reQ p))) := by rw [packQ_imQ_reQ]
    _ = _ := by rw [adj_packQ, imQ_packQ]

lemma rotate_one : rotate 1 = 1 := by
  refine ext_of_mulVec_single fun i => ?_
  rw [one_mulVec, rotate_mulVec, adj_one, imQ_packQ]

lemma rotate_mul : rotate (a*b) = rotate a * rotate b := by
  refine ext_of_mulVec_single fun i => ?_
  rw [rotate_mulVec, adj_mul, adj_im, adj_im, imQ_packQ, mulVec_mulVec]

lemma rotate_dot : (rotate a *ᵥ u) ⬝ᵥ (rotate a *ᵥ v) = u ⬝ᵥ v := by
  have h := adj_dot a (packQ u 0) (packQ v 0)
  rwa [adj_pure, adj_pure, dot_packQ, dot_packQ, add_left_inj] at h

lemma rotate_rad : rad (rotate a *ᵥ u) = rad u := by rw [rad, rotate_dot]; rfl

lemma rotate_cross3 :
    rotate a *ᵥ cross3 u v = cross3 (rotate a *ᵥ u) (rotate a *ᵥ v) := by
  have h := congrArg imQ (adj_mulQ a (packQ u 0) (packQ v 0))
  rwa [adj_im, mulQ_mul_pure, imQ_packQ, adj_pure, adj_pure, mulQ_mul_pure, imQ_packQ] at h

lemma rotate_transpose_mul : (rotate a)ᵀ * rotate a = 1 := by
  have h (u v : V 3) : u ⬝ᵥ (((rotate a)ᵀ * rotate a) *ᵥ v) = u ⬝ᵥ v := by
    rw [← mulVec_mulVec, dotProduct_mulVec, vecMul_transpose, rotate_dot]
  refine ext_of_mulVec_single fun i => ?_
  rw [one_mulVec]
  funext j
  simpa only [single_dotProduct, one_mul] using h (Pi.single j 1) (Pi.single i 1)

lemma rotate_mul_transpose : rotate a * (rotate a)ᵀ = 1 :=
  mul_eq_one_comm.mp (rotate_transpose_mul a)

lemma rotate_inv : rotate a⁻¹ = (rotate a)ᵀ :=
  left_inv_eq_right_inv (by rw [← rotate_mul, inv_mul_cancel, rotate_one])
    (rotate_mul_transpose a)

lemma rotate_det : (rotate a).det = 1 := by
  have hd (M : Mat 3 3) : M.det =
      (M *ᵥ Pi.single 0 1) ⬝ᵥ cross3 (M *ᵥ Pi.single 1 1) (M *ᵥ Pi.single 2 1) := by
    simp only [det_fin_three, mulVec_single, MulOpposite.op_one, one_smul, dotProduct,
      Fin.sum_univ_three, cross3, arr3_0, arr3_1, arr3_2, col_apply]
    rarith
  calc
    _ = (1 : Mat 3 3).det := by
      rw [hd, hd, ← rotate_cross3, rotate_dot, one_mulVec, one_mulVec, one_mulVec]
    _ = _ := Matrix.det_one

lemma mirror_mirror : mirror (mirror a) = a := by
  have h (a : S3) : (-a)⁻¹ = -(a⁻¹) := Subtype.ext (conjQ_neg a.1)
  rw [mirror, mirror, h, inv_inv]
  exact Subtype.ext (neg_neg a.1)

/-- Lift of the rotation by angle φ around +z. -/
def az (φ : ℝ) : S3 :=
  ⟨arr4 0 0 (Real.sin (φ/2)) (Real.cos (φ/2)), by
    rw [dotProduct, Fin.sum_univ_four, arr4_0, arr4_1, arr4_2, arr4_3, zero_mul,
      zero_add, zero_add, ← sq, ← sq, Real.sin_sq_add_cos_sq]⟩

lemma area_mp_mul_left : MeasurePreserving (a * ·) area3 area3 :=
  sph.mp_orthogonal (leftQ a.1) (fun x => by
    change rad (mulQ _ _) = _
    rw [rad, dot_mulQ, a.2, one_mul]; rfl) (fun _ => rfl)

lemma area_mp_mul_right : MeasurePreserving (· * a) area3 area3 :=
  sph.mp_orthogonal (rightQ a.1) (fun x => by
    change rad (mulQ _ _) = _
    rw [rad, dot_mulQ, a.2, mul_one]; rfl) (fun _ => rfl)

lemma area_mp_inv : MeasurePreserving Inv.inv area3 area3 :=
  sph.mp_orthogonal conjQL (fun x => congrArg Real.sqrt (dot_conjQ x x)) (fun _ => rfl)

lemma area_mp_neg : MeasurePreserving Neg.neg area3 area3 :=
  sph.mp_orthogonal (-LinearMap.id) (fun x => by
    change rad (-x) = _
    rw [rad, neg_dotProduct, dotProduct_neg, neg_neg]; rfl) (fun _ => rfl)

lemma area_mp_mirror : MeasurePreserving mirror area3 area3 :=
  area_mp_neg.comp area_mp_inv

lemma prob_mp_mul_left : MeasurePreserving (a * ·) prob3 prob3 :=
  (area_mp_mul_left a).smul_measure _

lemma prob_mp_mul_right : MeasurePreserving (· * a) prob3 prob3 :=
  (area_mp_mul_right a).smul_measure _

lemma prob_mp_inv : MeasurePreserving Inv.inv prob3 prob3 :=
  area_mp_inv.smul_measure _

lemma prob_mp_neg : MeasurePreserving Neg.neg prob3 prob3 :=
  area_mp_neg.smul_measure _

lemma prob_mp_mirror : MeasurePreserving mirror prob3 prob3 :=
  area_mp_mirror.smul_measure _

end S3

/-! ### Two-sphere -/

namespace S2

def rotate (q : S3) (x : S2) : S2 :=
  ⟨S3.rotate q *ᵥ x.1, by rw [S3.rotate_dot, x.2]⟩

lemma area_mp_rotate (q : S3) : MeasurePreserving (rotate q) area2 area2 :=
  sph.mp_orthogonal (matCL 3 3 (S3.rotate q)).toLinearMap (S3.rotate_rad q) (fun _ => rfl)

lemma prob_mp_rotate (q : S3) : MeasurePreserving (rotate q) prob2 prob2 :=
  (area_mp_rotate q).smul_measure _

lemma rotate_one (x : S2) : rotate 1 x = x :=
  Subtype.ext (show S3.rotate 1 *ᵥ x.1 = _ from by rw [S3.rotate_one, one_mulVec])

lemma rotate_mul (p q : S3) (x : S2) : rotate (p*q) x = rotate p (rotate q x) := by
  apply Subtype.ext
  change S3.rotate (p*q) *ᵥ x.1 = S3.rotate p *ᵥ (S3.rotate q *ᵥ x.1)
  rw [S3.rotate_mul, mulVec_mulVec]

lemma unit_longitude (φ z : ℝ) :
    let R := √(1-z^2)
    let x := arr3 (R * Real.cos φ) (R * Real.sin φ) (min 1 (max (-1) z))
    x ⬝ᵥ x = 1 := by
  dsimp only
  simp only [dotProduct, Fin.sum_univ_three, arr3_0, arr3_1, arr3_2, ← sq, mul_pow]
  rw [← mul_add, Real.cos_sq_add_sin_sq, mul_one]
  rcases le_total z (-1) with hz|hz
  · have hz' : 1-z^2 ≤ 0 := by nlinarith
    rw [Real.sqrt_eq_zero_of_nonpos hz', max_eq_left hz, min_eq_right (by norm_num)]
    norm_num
  rw [max_eq_right hz]
  rcases le_total 1 z with hz'|hz'
  · rw [Real.sqrt_eq_zero_of_nonpos (by nlinarith), min_eq_left hz']; norm_num
  · rw [Real.sq_sqrt (by nlinarith), min_eq_right hz', sub_add_cancel]

/-- Longitude and height (height clamped). -/
def longitude (φ z : ℝ) : S2 :=
  ⟨arr3 (√(1-z^2) * Real.cos φ) (√(1-z^2) * Real.sin φ)
    (min 1 (max (-1) z)), unit_longitude φ z⟩

/-- Rotation vector fields as a (redundant) frame. -/
def frame (x : S2) : Mat 2 3 :=
  sph.coframe x * Matrix.of fun i j => cross3 (Pi.single j 1) x.1 i

def coframe (x : S2) : Mat 3 2 :=
  (Matrix.of fun i j => cross3 (Pi.single i 1) x.1 j) * sph.frame x

end S2

section
variable {E : Type*} [NormedAddCommGroup E] [NormedSpace ℝ E]

abbrev Rderiv (i : Fin 3) (f : S2 → E) : S2 → E := frD S2 S2.frame i f
abbrev Rderivs (is : List (Fin 3)) (f : S2 → E) : S2 → E := frDs S2 S2.frame is f

@[simp]
lemma Rderivs_nil (f : S2 → E) : Rderivs [] f = f := rfl

lemma Rderivs_cons (i : Fin 3) (is : List (Fin 3)) (f : S2 → E) :
    Rderivs (i :: is) f = Rderiv i (Rderivs is f) := rfl

end

/-! ### Cylinder -/

lemma vprod13_symm (v : V 4) :
    (vprod 1 3).symm v = (fun _ => v 0, space v) := by
  apply Prod.ext <;> funext i <;> fin_cases i <;> rfl

lemma vprod13 (v : V 1 × V 3) :
    vprod 1 3 v = vecT (v.1 0) v.2 := by
  apply (vprod 1 3).symm.injective
  rw [ContinuousLinearEquiv.symm_apply_apply, vprod13_symm, vecT_zero, space_vecT]
  exact Prod.ext (by funext i; fin_cases i; rfl) rfl

namespace ESU

/-- The matrix of the mirror's differential in the cylinder frame. -/
def mirrorRot (p : ESU) : Mat 4 4 :=
  spatialBlock (-(S3.rotate p.2⁻¹))

def stereo : OpenPartialHomeomorph ESU (V 4) :=
  prodChart line S3 (line.chart (0:ℝ)) (sph.stereo true)

lemma stereo_apply (p : ESU) : stereo p = vecT p.1 (sph.stereo true p.2) :=
  vprod13 (fun _ => p.1, sph.stereo true p.2)

lemma stereo_symm (v : V 4) :
    stereo.symm v = (v 0, (sph.stereo true).symm (space v)) :=
  congrArg (fun x => (x.1 0, (sph.stereo true).symm x.2)) (vprod13_symm v)

lemma isChart_stereo {k : ℕ∞ω} : IsChart ESU k stereo :=
  (reg_line.isChart _).prod (sph.isChart true k)

lemma mem_stereo {p : ESU} : p ∈ stereo.source ↔ 1 + z p ≠ 0 := by
  calc
    _ ↔ p.2 ∈ (sph.stereo true).source :=
      ⟨fun h => h.1.2, fun h => ⟨⟨trivial,h⟩,trivial⟩⟩
    _ ↔ _ := by
      change 1 + 1 * z p ≠ 0 ↔ _
      rw [one_mul]

lemma stereo_target : stereo.target = Set.univ :=
  Set.eq_univ_of_forall fun _ => ⟨trivial, trivial, trivial⟩

lemma cd_stereo_symm {k : ℕ∞ω} : Cd (flat 4) ESU k stereo.symm :=
  fun _ => isChart_stereo.symm_cdAt (by rw [stereo_target]; trivial)

end ESU

/-- Structure constants of the cylinder frame. -/
def bracketE (i j k : Fin 4) : ℝ :=
  Fin.cases 0 (fun a =>
    Fin.cases 0 (fun b =>
      Fin.cases 0 (fun c => -2 * eps3 a b c) k) j) i

lemma bracketE_zero_left (j k : Fin 4) : bracketE 0 j k = 0 := rfl

lemma bracketE_zero_mid (i k : Fin 4) : bracketE i 0 k = 0 := by
  cases i using Fin.cases <;> simp only [bracketE, Fin.cases_zero, Fin.cases_succ]

lemma bracketE_zero_right (i j : Fin 4) : bracketE i j 0 = 0 := by
  cases i using Fin.cases <;> cases j using Fin.cases <;>
    simp only [bracketE, Fin.cases_zero, Fin.cases_succ]

lemma bracketE_succ (i j k : Fin 3) :
    bracketE i.succ j.succ k.succ = -2 * eps3 i j k := by
  simp only [bracketE, Fin.cases_succ]

end

end OAI.MathematicalPhysics.VacuumCollapse.SmoothBranching.ADS
