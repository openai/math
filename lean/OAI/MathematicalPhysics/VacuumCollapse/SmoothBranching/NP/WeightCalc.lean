module

public import OAI.MathematicalPhysics.VacuumCollapse.SmoothBranching.NP.Weight
public import OAI.MathematicalPhysics.VacuumCollapse.SmoothBranching.Cartan.Frame

/-!
# Cartan grading algebra

Slot, boost, encoding and regularity lemmas. See `News.Weight`.
-/

namespace OAI.MathematicalPhysics.VacuumCollapse.SmoothBranching.NP

set_option autoImplicit false

@[expose] public section
noncomputable section
open scoped VacuumCollapse.Extensions.Matrix

open Cartan Matrix
open scoped ContDiff Matrix.Norms.Elementwise
open scoped FastInstances FastInstances.Elementwise FastInstances.Normed
sb_fix_matrix

/-! ## Linearity

Use for example `lin_lower.map_smul`, `(lin_decode b).map_sub`.
-/

lemma Extensions.IsLinearMap.map_fsum {E F ι : Type*}
    [AddCommMonoid E] [AddCommMonoid F] [Module ℝ E] [Module ℝ F]
    {f : E → F} (hf : IsLinearMap ℝ f) (s : Finset ι) (g : ι → E) :
    f (∑ i ∈ s, g i) = ∑ i ∈ s, f (g i) :=
  map_sum (hf.mk' f) g s

def Extensions.IsLinearMap.realCLM {E F : Type*}
    [NormedAddCommGroup E] [NormedAddCommGroup F] [NormedSpace ℝ E] [NormedSpace ℝ F]
    [FiniteDimensional ℝ E]
    {f : E → F} (hf : IsLinearMap ℝ f) : E →L[ℝ] F :=
  (hf.mk' f).toContinuousLinearMap

lemma lin_upper : IsLinearMap ℝ upper where
  map_add a b := by funext i; simp only [upper, _root_.add_mul, Matrix.add_apply, Pi.add_apply]
  map_smul c a := by funext i; simp only [upper, smul_mul, Matrix.smul_apply, Pi.smul_apply]

lemma lin_bivector : IsLinearMap ℝ bivector where
  map_add h k := by
    ext i j
    simp only [bivector, of_apply, Matrix.add_apply]
    split_ifs <;> simp [add_comm]
  map_smul c h := by
    ext i j
    simp only [bivector, of_apply, Matrix.smul_apply]
    split_ifs <;> simp

lemma lin_lower : IsLinearMap ℝ lower where
  map_add h k := by rw [lower, lin_bivector.map_add, Matrix.add_mul]; rfl
  map_smul c h := by rw [lower, lin_bivector.map_smul, smul_mul]; rfl

lemma lin_wRow : IsLinearMap ℝ wRow := ⟨fun _ _ => rfl, fun _ _ => rfl⟩

lemma lin_decode (b : Mat 4 4) : IsLinearMap ℝ (decode b) where
  map_add w v := by
    funext i
    simp only [decode, lin_wRow.map_add, Pi.add_apply, lin_lower.map_add,
      smul_add, Finset.sum_add_distrib]
  map_smul c w := by
    funext i
    simp only [decode, lin_wRow.map_smul, Pi.smul_apply, lin_lower.map_smul,
      Finset.smul_sum, smul_comm c]

lemma lin_encode (b : Mat 4 4) : IsLinearMap ℝ (encode b) where
  map_add a a' := by
    funext i
    simp only [encode, Pi.add_apply, lin_upper.map_add, mul_add, Finset.sum_add_distrib]
  map_smul c a := by
    funext i
    simp only [encode, Pi.smul_apply, lin_upper.map_smul, smul_eq_mul, Finset.mul_sum,
      mul_left_comm c]

lemma lin_boostAdj (d : ℝ) : IsLinearMap ℝ (boostAdj d) where
  map_add a a' := by rw [boostAdj, Matrix.mul_add, Matrix.add_mul]; rfl
  map_smul c a := by rw [boostAdj, Matrix.mul_smul, smul_mul]; rfl

lemma lin_boostA (d : ℝ) : IsLinearMap ℝ (boostA d) where
  map_add a a' := by
    funext i
    simp only [boostA, Pi.add_apply, (lin_boostAdj d).map_add, smul_add]
  map_smul c a := by
    funext i
    simp only [boostA, Pi.smul_apply, (lin_boostAdj d).map_smul]
    exact smul_comm ..

lemma lin_boostI (d : ℝ) : IsLinearMap ℝ (boostI d) where
  map_add v w := by rw [boostI, mulVec_add, smul_add]; rfl
  map_smul c v := by rw [boostI, mulVec_smul, smul_comm]; rfl

/-- Row scaling, with the connection weights (one fewer power than `scaleH`). -/
def scaleU (d : ℝ) (h : HVal) : HVal :=
  fun i => d ^ (pairGrade i).val * h i

lemma lin_scaleU (d : ℝ) : IsLinearMap ℝ (scaleU d) where
  map_add _ _ := funext fun _ => mul_add ..
  map_smul _ _ := funext fun _ => mul_left_comm ..

lemma lin_scaleW (d : ℝ) : IsLinearMap ℝ (scaleW d) where
  map_add _ _ := funext fun _ => mul_add ..
  map_smul _ _ := funext fun _ => mul_left_comm ..

lemma lin_scaleH (d : ℝ) : IsLinearMap ℝ (scaleH d) where
  map_add _ _ := funext fun _ => mul_add ..
  map_smul _ _ := funext fun _ => mul_left_comm ..

lemma decode_add_left (b b' : Mat 4 4) (w : WVal) :
    decode (b + b') w = decode b w + decode b' w := by
  funext i
  simp only [decode, Matrix.add_apply, add_smul, Pi.add_apply, Finset.sum_add_distrib]

lemma decode_smul_left (c : ℝ) (b : Mat 4 4) (w : WVal) :
    decode (c • b) w = c • decode b w := by
  funext i
  simp only [decode, Matrix.smul_apply, smul_eq_mul, mul_smul, Finset.smul_sum, Pi.smul_apply]

open NP.Extensions

def decodeCLM : Mat 4 4 →L[ℝ] WVal →L[ℝ] Fiber :=
  IsLinearMap.realCLM (f := fun b => (lin_decode b).realCLM)
    ⟨fun b b' => ContinuousLinearMap.ext fun w => decode_add_left b b' w,
     fun c b => ContinuousLinearMap.ext fun w => decode_smul_left c b w⟩

lemma decodeCLM_apply (b : Mat 4 4) (w : WVal) : decodeCLM b w = decode b w := rfl

/-! ## Upper entries -/

section

variable {m : Mat 6 6}

lemma lower_mul_tau (h : HVal) : lower h * tau = bivector h := by
  rw [lower, Matrix.mul_assoc, tau_mul_tau, Matrix.mul_one]

lemma upper_lower (h : HVal) : upper (lower h) = h := by
  funext i
  rw [upper, lower_mul_tau, bivector, of_apply, dite_eq_left i.property]

lemma transpose_bivector (h : HVal) : (bivector h)ᵀ = -bivector h := by
  ext i j
  simp only [transpose_apply, Matrix.neg_apply, bivector, of_apply]
  split_ifs with hji hij
  · exact False.elim ((not_lt_of_ge hji.le) hij)
  · rw [neg_neg]
  · rfl
  · rw [neg_zero]

lemma skew_lower (h : HVal) : skew (lower h) := by
  rw [skew, lower, transpose_mul, transpose_tau, transpose_bivector, Matrix.mul_neg,
    Matrix.neg_mul, Matrix.mul_assoc, neg_add_cancel]

lemma transpose_mul_tau (hm : skew m) : (m * tau)ᵀ = -(m * tau) := by
  have h := congrArg (· * tau) hm.adj_eq
  rw [adj, Matrix.mul_assoc, tau_mul_tau, Matrix.mul_one, Matrix.neg_mul] at h
  rw [transpose_mul, transpose_tau, h]

lemma bivector_upper (hm : skew m) : bivector (upper m) = m * tau := by
  ext i j
  have h := congrArg (fun k => k j i) (transpose_mul_tau hm)
  change (m * tau) i j = -(m * tau) j i at h
  rw [bivector, of_apply]
  split_ifs with hij hji
  · rfl
  · exact h.symm
  · obtain rfl := le_antisymm (le_of_not_gt hji) (le_of_not_gt hij)
    linarith only [h]

lemma lower_upper (hm : skew m) : lower (upper m) = m := by
  rw [lower, bivector_upper hm, Matrix.mul_assoc, tau_mul_tau, Matrix.mul_one]

/-! ## Encoding and decoding -/

variable {a : Fiber} {b : Mat 4 4}

lemma skew_decode (b : Mat 4 4) (w : WVal) (i : Fin 4) : skew (decode b w i) :=
  skew_sum fun _ _ => (skew_lower _).smul _

lemma upper_decode (b : Mat 4 4) (w : WVal) (i : Fin 4) :
    upper (decode b w i) = ∑ j, b j i • wRow w j := by
  simp only [decode, lin_upper.map_fsum, lin_upper.map_smul, upper_lower]

lemma wRow_encode (b : Mat 4 4) (a : Fiber) (i : Fin 4) :
    wRow (encode b a) i = ∑ j, b⁻¹ j i • upper (a j) := by
  funext p
  rw [Finset.sum_apply]; rfl

lemma lower_encode (ha : ∀ i, skew (a i)) (b : Mat 4 4) (i : Fin 4) :
    lower (wRow (encode b a) i) = ∑ j, b⁻¹ j i • a j := by
  simp only [wRow_encode, lin_lower.map_fsum, lin_lower.map_smul, lower_upper (ha _)]

lemma pullIndex_mul {E : Type*} [AddCommMonoid E] [Module ℝ E]
    (m k : Mat 4 4) (v : Fin 4 → E) (i : Fin 4) :
    ∑ j, k j i • ∑ l, m l j • v l = ∑ l, (m * k) l i • v l := by
  simp only [Finset.smul_sum, smul_smul, Matrix.mul_apply, Finset.sum_smul]
  rw [Finset.sum_comm]
  refine Finset.sum_congr rfl fun l _ => Finset.sum_congr rfl fun j _ => ?_
  rw [mul_comm]

lemma pullIndex_one {E : Type*} [AddCommMonoid E] [Module ℝ E]
    (v : Fin 4 → E) (i : Fin 4) :
    ∑ j, (1 : Mat 4 4) j i • v j = v i := by
  simp [Matrix.one_apply]

lemma wRow_ext {w w' : WVal} (h : ∀ i, wRow w i = wRow w' i) : w = w' :=
  funext fun s => congrFun (h s.1) s.2

lemma encode_decode (hb : b.det ≠ 0) (w : WVal) : encode b (decode b w) = w := by
  apply wRow_ext
  intro i
  simp only [wRow_encode, upper_decode, pullIndex_mul,
    mul_nonsing_inv _ (isUnit_iff_ne_zero.mpr hb), pullIndex_one]

lemma decode_encode (hb : b.det ≠ 0) (ha : ∀ i, skew (a i)) :
    decode b (encode b a) = a := by
  funext i
  simp only [decode, lower_encode ha, pullIndex_mul,
    nonsing_inv_mul _ (isUnit_iff_ne_zero.mpr hb), pullIndex_one]

lemma decode_mul (b k : Mat 4 4) (w : WVal) (i : Fin 4) :
    decode (b * k) w i = ∑ j, k j i • decode b w j :=
  (pullIndex_mul b k (fun l => lower (wRow w l)) i).symm

lemma encode_pull (a : Fiber) (b : Mat 4 4) {k : Mat 4 4} (hk : k.det ≠ 0) :
    encode (b * k) (fun i => ∑ j, k j i • a j) = encode b a := by
  apply wRow_ext
  intro i
  simp only [wRow_encode, lin_upper.map_fsum, lin_upper.map_smul]
  rw [pullIndex_mul k _ (fun j => upper (a j)), Matrix.mul_inv_rev,
    ← Matrix.mul_assoc, mul_nonsing_inv _ (isUnit_iff_ne_zero.mpr hk), Matrix.one_mul]

/-! ## Tractor boost -/

variable (d c : ℝ)

lemma boost_top (v : V 6) : (boost d *ᵥ v) 0 = d⁻¹ * v 0 :=
  mulVec_diagonal ..

lemma boost_bottom (v : V 6) : (boost d *ᵥ v) 1 = d * v 1 :=
  mulVec_diagonal ..

lemma middle_boost (v : V 6) : middle (boost d *ᵥ v) = middle v := by
  funext i
  rw [middle_apply, boost, mulVec_diagonal, tx_succ, tx_succ, Pi.one_apply, one_mul, middle_apply]

lemma boost_X : boost d *ᵥ X = d • X := by
  apply slots_ext
  · simp [boost_top]
  · exact boost_bottom ..
  · rw [middle_boost, middle_smul, middle_X, smul_zero]

lemma boost_Y₀ : boost d *ᵥ Y₀ = d⁻¹ • Y₀ := by
  apply slots_ext
  · exact boost_top ..
  · simp [boost_bottom]
  · rw [middle_boost, middle_smul, middle_Y₀, smul_zero]

lemma factor_boost : factor (boost d) = d⁻¹ := factor_eq (boost_X d)

lemma quotientMap_boost : quotientMap (boost d) = 1 := by
  apply ext_of_mulVec_single
  intro i
  rw [quotientMap_mulVec, middle_boost, middle_ofMiddle, one_mulVec]

lemma transpose_boost : (boost d)ᵀ = boost d := diagonal_transpose _

lemma boostI_top (v : V 6) : boostI d v 0 = d⁻¹ ^ 2 * v 0 := by
  rw [boostI, Pi.smul_apply, smul_eq_mul, boost_top, ← mul_assoc, sq]

lemma middle_boostI (v : V 6) : middle (boostI d v) = d⁻¹ • middle v := by
  rw [boostI, middle_smul, middle_boost]

lemma boost_one : boost 1 = 1 := by
  apply ext_of_mulVec_single
  intro i
  rw [one_mulVec]
  exact slots_ext (by rw [boost_top, inv_one, one_mul])
    (by rw [boost_bottom, one_mul]) (middle_boost ..)

lemma boost_mul : boost (d * c) = boost d * boost c := by
  apply ext_of_mulVec_single
  intro i
  rw [← mulVec_mulVec]
  apply slots_ext
  · rw [boost_top, boost_top, boost_top, mul_inv, mul_assoc]
  · rw [boost_bottom, boost_bottom, boost_bottom, mul_assoc]
  · rw [middle_boost, middle_boost, middle_boost]

lemma boostI_one (v : V 6) : boostI 1 v = v := by
  rw [boostI, boost_one, inv_one, one_mulVec, one_smul]

lemma boostI_mul (v : V 6) : boostI (d * c) v = boostI d (boostI c v) := by
  rw [boostI, boostI, boostI, boost_mul, mul_inv, mul_smul, mulVec_smul, mulVec_mulVec]

lemma boostAdj_one (m : Mat 6 6) : boostAdj 1 m = m := by
  rw [boostAdj, inv_one, boost_one, Matrix.one_mul, Matrix.mul_one]

lemma boostAdj_comp (m : Mat 6 6) :
    boostAdj (d * c) m = boostAdj d (boostAdj c m) := by
  simp only [boostAdj, _root_.mul_inv_rev, boost_mul, Matrix.mul_assoc]

lemma boostA_one (a : Fiber) : boostA 1 a = a := by
  funext i; rw [boostA, boostAdj_one, one_smul]

lemma boostA_mul (a : Fiber) : boostA (d * c) a = boostA d (boostA c a) := by
  funext i
  rw [boostA, boostA, boostA, boostAdj_comp, mul_smul, (lin_boostAdj d).map_smul]

section

variable {d} (hd : d ≠ 0)
include hd

lemma inv_boost : (boost d)⁻¹ = boost d⁻¹ := by
  apply inv_eq_right_inv
  rw [← boost_mul, mul_inv_cancel₀ hd, boost_one]

lemma pair_boost (v w : V 6) : pair (boost d *ᵥ v) (boost d *ᵥ w) = pair v w := by
  simp only [pair_slots, boost_top, boost_bottom, middle_boost]
  rw [mul_mul_mul_comm d⁻¹ _ d, mul_mul_mul_comm d _ d⁻¹,
    mul_inv_cancel₀ hd, inv_mul_cancel₀ hd, one_mul, one_mul]

lemma isGauge_boost : IsGauge (boost d) :=
  ⟨(isOrtho_iff_pair.mpr (pair_boost hd)), _, boost_X d⟩

lemma adj_boost : adj (boost d) = boost d⁻¹ := by
  rw [(isGauge_boost hd).ortho.adj_eq, inv_boost hd]

lemma boostI_bottom (v : V 6) : boostI d v 1 = v 1 := by
  rw [boostI, Pi.smul_apply, smul_eq_mul, boost_bottom, inv_mul_cancel_left₀ hd]

lemma pair_boostI (v w : V 6) :
    pair (boostI d v) (boostI d w) = d⁻¹ ^ 2 * pair v w := by
  rw [boostI, boostI, pair_smul_left, pair_smul_right, pair_boost hd, sq, mul_assoc]

lemma boostAdj_right (m : Mat 6 6) : boostAdj d m * boost d = boost d * m := by
  rw [boostAdj, Matrix.mul_assoc, ← boost_mul, inv_mul_cancel₀ hd, boost_one, Matrix.mul_one]

lemma boostAdj_mulVec (m : Mat 6 6) (v : V 6) :
    boostAdj d m *ᵥ (boost d *ᵥ v) = boost d *ᵥ (m *ᵥ v) := by
  rw [mulVec_mulVec, boostAdj_right hd, mulVec_mulVec]

lemma boostAdj_mul (m m' : Mat 6 6) :
    boostAdj d (m * m') = boostAdj d m * boostAdj d m' := by
  calc
    _ = (boost d * m) * (m' * boost d⁻¹) := by simp only [boostAdj, Matrix.mul_assoc]
    _ = _ := by rw [← boostAdj_right hd m, Matrix.mul_assoc, ← Matrix.mul_assoc _ m']; rfl

lemma skew_boostAdj (hm : skew m) : skew (boostAdj d m) := by
  rw [boostAdj, ← inv_boost hd]
  exact (isGauge_boost hd).ortho.skew_conj hm

lemma skew_boostA (ha : ∀ i, skew (a i)) (i : Fin 4) : skew (boostA d a i) :=
  (skew_boostAdj hd (ha i)).smul _

lemma e_boostA (a : Fiber) (i : Fin 4) :
    e (boostA d a) i = boost d *ᵥ e a i := by
  rw [e, boostA, smul_mulVec, ← mulVec_smul, ← boost_X, boostAdj_mulVec hd]; rfl

lemma coframe_boostA (a : Fiber) : coframe (boostA d a) = coframe a := by
  ext i j
  rw [coframe, of_apply, e_boostA hd, middle_boost]; rfl

lemma metric_boostA (a : Fiber) : metric (boostA d a) = metric a := by
  ext i j
  rw [metric_apply, e_boostA hd, e_boostA hd, pair_boost hd, metric_apply]

lemma good_boostA (ha : Good a) : Good (boostA d a) :=
  ⟨skew_boostA hd ha.sk, by rw [metric_boostA hd]; exact ha.det⟩

lemma boostA_mulVec (a : Fiber) (i : Fin 4) (v : V 6) :
    boostA d a i *ᵥ boostI d v = d • boostI d (a i *ᵥ v) := by
  rw [boostA, smul_mulVec, boostI, mulVec_smul, boostAdj_mulVec hd]; rfl

lemma Y_boostA (ha : Good a) : Y (boostA d a) = d • (boost d *ᵥ Y a) := by
  have hg := good_boostA hd ha
  apply hg.basis.unique
  refine ⟨hg.frame, ?_, ?_, fun i => ?_⟩
  · rw [pair_smul_right, ← pair_smul_left, ← boost_X, pair_boost hd, ha.basis.unit]
  · rw [pair_smul_left, pair_smul_right, pair_boost hd, ha.basis.null_y, mul_zero, mul_zero]
  · rw [pair_smul_left, e_boostA hd, pair_boost hd, ha.basis.orth_y, mul_zero]

lemma pair_boostI_Y (ha : Good a) (v : V 6) :
    pair (boostI d v) (Y (boostA d a)) = pair v (Y a) := by
  rw [Y_boostA hd ha, boostI, pair_smul_left, pair_smul_right, pair_boost hd,
    inv_mul_cancel_left₀ hd]

end

/-! ## Weights -/

lemma wRow_scaleW (w : WVal) (i : Fin 4) :
    wRow (scaleW d w) i = scaleU d (wRow w i) := rfl

lemma scaleH_eq (h : HVal) : scaleH d h = d • scaleU d h := by
  funext i
  rw [scaleH, pow_succ', mul_assoc]; rfl

lemma scaleW_one (v : WVal) : scaleW 1 v = v := by
  funext i; rw [scaleW, one_pow, one_mul]

lemma scaleW_mul (v : WVal) : scaleW (d * c) v = scaleW d (scaleW c v) := by
  funext i; rw [scaleW, mul_pow, mul_assoc]; rfl

lemma scaleH_one (v : HVal) : scaleH 1 v = v := by
  funext i; rw [scaleH, one_pow, one_mul]

lemma scaleH_mul (v : HVal) : scaleH (d * c) v = scaleH d (scaleH c v) := by
  funext i; rw [scaleH, mul_pow, mul_assoc]; rfl

lemma scaleU_one (v : HVal) : scaleU 1 v = v := by
  funext i; rw [scaleU, one_pow, one_mul]

lemma scaleU_mul (v : HVal) : scaleU (d * c) v = scaleU d (scaleU c v) := by
  funext i; rw [scaleU, mul_pow, mul_assoc]; rfl

section

variable {d} (hd : d ≠ 0)

private lemma weight_aux (i : Fin 6) :
    tx d⁻¹ (tx d 1) i = if i = 0 then d⁻¹ else if i = 1 then d else 1 := by
  cases i using Fin.cases with
  | zero => rfl
  | succ i =>
    cases i using Fin.cases with
    | zero => rfl
    | succ i =>
      have h0 : i.succ.succ ≠ 0 := Fin.succ_ne_zero _
      have h1 : i.succ.succ ≠ 1 :=
        fun h => i.succ_ne_zero (Fin.succ_injective _ h)
      rw [tx_succ, tx_succ, ite_eq_right h0, ite_eq_right h1]
      rfl

include hd

lemma weight_pair (i : PairIdx) :
    d * tx d⁻¹ (tx d (1 : V 4)) i.val.1 * tx d⁻¹ (tx d (1 : V 4)) i.val.2
    = d ^ (pairGrade i).val := by
  have hi := i.property
  have h0 : i.val.2 ≠ 0 := by omega
  rw [weight_aux, weight_aux, ite_eq_right h0, pairGrade]
  by_cases h : i.val.1 = 0
  · rw [ite_eq_left h, ite_eq_left h, mul_inv_cancel₀ hd, one_mul]
    split <;> simp
  · have h1 : i.val.2 ≠ 1 := by omega
    rw [ite_eq_right h, ite_eq_right h, ite_eq_right h1, mul_one]
    split <;> simp [sq]

lemma boostAdj_mul_tau (m : Mat 6 6) :
    boostAdj d m * tau = boost d * (m * tau) * boost d := by
  rw [boostAdj, ← adj_boost hd, adj, transpose_boost]
  simp only [Matrix.mul_assoc, tau_mul_tau, Matrix.mul_one]

lemma upper_boostAdj (m : Mat 6 6) :
    upper (d • boostAdj d m) = scaleU d (upper m) := by
  funext i
  rw [scaleU, upper, upper, smul_mul, boostAdj_mul_tau hd, Matrix.smul_apply,
    boost, mul_diagonal, diagonal_mul, smul_eq_mul, ← weight_pair hd]
  ring

lemma lower_scaleU (h : HVal) :
    lower (scaleU d h) = d • boostAdj d (lower h) := by
  rw [← lower_upper ((skew_boostAdj hd (skew_lower h)).smul d),
    upper_boostAdj hd, upper_lower]

lemma lower_scaleH (h : HVal) :
    lower (scaleH d h) = d ^ 2 • boostAdj d (lower h) := by
  rw [scaleH_eq, lin_lower.map_smul, lower_scaleU hd, sq, mul_smul]

lemma decode_scaleW (b : Mat 4 4) (w : WVal) :
    decode b (scaleW d w) = boostA d (decode b w) := by
  funext i
  simp only [boostA, decode, wRow_scaleW, lower_scaleU hd, (lin_boostAdj d).map_fsum,
    (lin_boostAdj d).map_smul, Finset.smul_sum, smul_comm d]

lemma encode_boostA (b : Mat 4 4) (a : Fiber) :
    encode b (boostA d a) = scaleW d (encode b a) := by
  refine wRow_ext fun i => ?_
  simp only [wRow_scaleW, wRow_encode, boostA, upper_boostAdj hd,
    (lin_scaleU d).map_fsum, (lin_scaleU d).map_smul]

end

end

/-! ## Smoothness -/

section
open SmoothBranching.Extensions

variable {E : Type*} [NormedAddCommGroup E] [NormedSpace ℝ E] {x : E} {k : ℕ∞ω}
  {d : E → ℝ} {m : E → Mat 6 6} {v : E → V 6} {a : E → Fiber}
  {b : E → Mat 4 4} {w : E → WVal} {h : E → HVal}

lemma cd_upper (hm : ContDiffAt ℝ k m x) :
    ContDiffAt ℝ k (fun y => upper (m y)) x :=
  lin_upper.realCLM.contDiff.contDiffAt.comp x hm

lemma cd_lower (hh : ContDiffAt ℝ k h x) :
    ContDiffAt ℝ k (fun y => lower (h y)) x :=
  lin_lower.realCLM.contDiff.contDiffAt.comp x hh

lemma cd_encode (hb : ContDiffAt ℝ k b x) (ha : ContDiffAt ℝ k a x)
    (hd : (b x).det ≠ 0) :
    ContDiffAt ℝ k (fun y => encode (b y) (a y)) x :=
  contDiffAt_pi.mpr fun s => ContDiffAt.sum fun j _ =>
    ((hb.matrix_inv hd).matrix_elem j s.1).mul
      (contDiffAt_pi.mp (cd_upper (contDiffAt_pi.mp ha j)) s.2)

lemma cd_decode (hb : ContDiffAt ℝ k b x) (hw : ContDiffAt ℝ k w x) :
    ContDiffAt ℝ k (fun y => decode (b y) (w y)) x :=
  (decodeCLM.contDiff.contDiffAt.comp x hb).clm_apply hw

lemma cd_scaleW (hd : ContDiffAt ℝ k d x) (hw : ContDiffAt ℝ k w x) :
    ContDiffAt ℝ k (fun y => scaleW (d y) (w y)) x :=
  contDiffAt_pi.mpr fun i => (hd.pow (grade i).val).mul (contDiffAt_pi.mp hw i)

lemma cd_scaleH (hd : ContDiffAt ℝ k d x) (hh : ContDiffAt ℝ k h x) :
    ContDiffAt ℝ k (fun y => scaleH (d y) (h y)) x :=
  contDiffAt_pi.mpr fun i => (hd.pow ((pairGrade i).val + 1)).mul (contDiffAt_pi.mp hh i)

lemma cd_scaleU (hd : ContDiffAt ℝ k d x) (hh : ContDiffAt ℝ k h x) :
    ContDiffAt ℝ k (fun y => scaleU (d y) (h y)) x :=
  contDiffAt_pi.mpr fun i => (hd.pow (pairGrade i).val).mul (contDiffAt_pi.mp hh i)

lemma cd_boost (hd : ContDiffAt ℝ k d x) (hne : d x ≠ 0) :
    ContDiffAt ℝ k (fun y => boost (d y)) x := by
  refine contDiffAt_matrix.mpr fun i j => ?_
  by_cases hij : i = j
  · subst j
    simp only [boost, diagonal_apply_eq]
    exact contDiffAt_pi.mp ((hd.inv hne).tx (hd.tx contDiffAt_const)) i
  · simp only [boost, diagonal_apply_ne _ hij]
    exact contDiffAt_const

lemma cd_boostAdj (hd : ContDiffAt ℝ k d x) (hne : d x ≠ 0)
    (hm : ContDiffAt ℝ k m x) :
    ContDiffAt ℝ k (fun y => boostAdj (d y) (m y)) x :=
  ((cd_boost hd hne).matrix_mul hm).matrix_mul
    (cd_boost (hd.inv hne) (inv_ne_zero hne))

lemma cd_boostI (hd : ContDiffAt ℝ k d x) (hne : d x ≠ 0)
    (hv : ContDiffAt ℝ k v x) :
    ContDiffAt ℝ k (fun y => boostI (d y) (v y)) x :=
  (hd.inv hne).smul ((cd_boost hd hne).matrix_mulVec hv)

lemma cd_boostA (hd : ContDiffAt ℝ k d x) (hne : d x ≠ 0)
    (ha : ContDiffAt ℝ k a x) :
    ContDiffAt ℝ k (fun y => boostA (d y) (a y)) x :=
  contDiffAt_pi.mpr fun i => hd.smul (cd_boostAdj hd hne (contDiffAt_pi.mp ha i))

end

/-! ## Allowing scale zero -/

lemma coframe_decode_scaleW (d : ℝ) (b : Mat 4 4) (w : WVal) :
    coframe (decode b (scaleW d w)) = coframe (decode b w) := by
  have hc : Continuous fun c => coframe (decode b (scaleW c w)) := by
    refine continuous_iff_continuousAt.mpr fun _ => ContDiffAt.continuousAt (n := ∞) (𝕜 := ℝ) ?_
    exact cd_coframe (cd_decode contDiffAt_const (cd_scaleW contDiffAt_id contDiffAt_const))
  have he (c : ℝ) (h : c ≠ 0) :
      coframe (decode b (scaleW c w)) = coframe (decode b w) := by
    rw [decode_scaleW h, coframe_boostA h]
  exact congrFun (Continuous.ext_on (dense_compl_singleton (0 : ℝ))
    hc continuous_const (fun c h => he c h)) d

lemma metric_decode_scaleW (d : ℝ) (b : Mat 4 4) (w : WVal) :
    metric (decode b (scaleW d w)) = metric (decode b w) := by
  rw [metric_eq (skew_decode b _), coframe_decode_scaleW, metric_eq (skew_decode b _)]

/-- Polynomial action on skew connections, agreeing with `boostA` at nonzero scales.
At zero projects to weight zero. -/
def regBoostA (d : ℝ) (a : Fiber) : Fiber :=
  decode 1 (scaleW d (encode 1 a))

private lemma det1 : (1 : Mat 4 4).det ≠ 0 := by rw [det_one]; exact one_ne_zero

lemma cd_regBoostA {E : Type*} [NormedAddCommGroup E] [NormedSpace ℝ E]
    {x : E} {k : ℕ∞ω} {d : E → ℝ} {a : E → Fiber}
    (hd : ContDiffAt ℝ k d x) (ha : ContDiffAt ℝ k a x) :
    ContDiffAt ℝ k (fun y => regBoostA (d y) (a y)) x :=
  cd_decode contDiffAt_const (cd_scaleW hd (cd_encode contDiffAt_const ha det1))

lemma skew_regBoostA (d : ℝ) (a : Fiber) (i : Fin 4) : skew (regBoostA d a i) :=
  skew_decode ..

lemma regBoostA_mul (d c : ℝ) (a : Fiber) :
    regBoostA (d * c) a = regBoostA d (regBoostA c a) := by
  simp only [regBoostA, encode_decode det1, scaleW_mul]

variable (d : ℝ) {a : Fiber}

lemma coframe_regBoostA (ha : ∀ i, skew (a i)) : coframe (regBoostA d a) = coframe a := by
  rw [regBoostA, coframe_decode_scaleW, decode_encode det1 ha]

lemma metric_regBoostA (ha : ∀ i, skew (a i)) : metric (regBoostA d a) = metric a := by
  rw [regBoostA, metric_decode_scaleW, decode_encode det1 ha]

lemma good_regBoostA (ha : Good a) : Good (regBoostA d a) :=
  ⟨skew_regBoostA d a, by rw [metric_regBoostA d ha.sk]; exact ha.det⟩

variable {d}

lemma regBoostA_eq (hd : d ≠ 0) (ha : ∀ i, skew (a i)) :
    regBoostA d a = boostA d a := by
  rw [regBoostA, decode_scaleW hd, decode_encode det1 ha]

end
end

end OAI.MathematicalPhysics.VacuumCollapse.SmoothBranching.NP
