module
public import OAI.NumberTheory.BSD.C04.E.Jet
public import OAI.NumberTheory.BSD.C04.E.Diag
import OAI.NumberTheory.BSD.C04.B.Complete.JetRows
import OAI.NumberTheory.BSD.C02.Tape.Integrity
import OAI.NumberTheory.RankCircuits.Place.Basic

/-!
# Jet matrix algebra for layout axes

Square tensor product rules and invertibility; compatibility of row
conditions with choice of coefficient field/prime and omission of axes;
pricing with axis depth penalties for row masks.
-/

public section
noncomputable section
set_option autoImplicit false

namespace OAI.NumberTheory.BSD.C04.Layout
open C02 Filter Finset RankCircuits RankCircuits.EC

variable {s : Scale} {X : Coord s} {ι : Type} {a : ι → ℝ} (l : Layout X a)

lemma pos_d (n : ℕ+) (j : X n) (i : ι) : 0 < l.d n i :=
  Nat.zero_lt_of_lt ((l.idx n j).2 i).isLt

lemma y_le_y {n : ℕ+} {j k : X n} {i : ι} (h : (l.idx n j).2 i ≤ (l.idx n k).2 i) :
    l.y n j i ≤ l.y n k i := by
  exact div_le_div_of_nonneg_right (mul_le_mul_of_nonneg_left
    (add_le_add_left (Nat.cast_le.mpr h) _) (l.pos _).le) (Nat.cast_nonneg _)

variable [Fintype ι] {κ : Type} [Fintype κ]

section Prod
variable {R : Type*} [CommSemiring R] (n : ℕ+)
  (M N : (i : ι) → Matrix (Fin (l.d n i)) (Fin (l.d n i)) R)

open Classical in
lemma prod_apply (j k : X n) :
    l.prod n M j k = if (l.idx n j).1 = (l.idx n k).1 then
      ∏ i, M i ((l.idx n j).2 i) ((l.idx n k).2 i) else 0 := rfl

lemma prod_one [DecidableEq (X n)] :
    l.prod (R := R) n (fun _ ↦ 1) = 1 := by
  classical
  ext j k
  simp only [prod_apply, Matrix.one_apply, Fintype.prod_ite_zero, prod_const_one,
    ← ite_and, ← funext_iff, ← Prod.ext_iff, Equiv.apply_eq_iff_eq]

lemma prod_mul_prod :
    l.prod n M * l.prod n N = l.prod n (fun i ↦ M i * N i) := by
  classical
  ext j k
  rw [Matrix.mul_apply, ← (l.idx n).symm.sum_comp, Fintype.sum_prod_type]
  simp only [prod_apply, Equiv.apply_symm_apply, ite_mul, zero_mul, sum_ite_irrel, sum_const_zero]
  rw [sum_ite_eq, ite_eq_left (mem_univ _)]
  simp only [mul_ite, mul_zero, sum_ite_irrel, sum_const_zero, ← prod_mul_distrib,
    Matrix.mul_apply, Fintype.prod_sum]

lemma factor_ne {j k : X n} (h : l.prod n M j k ≠ 0) (i : ι) :
    M i ((l.idx n j).2 i) ((l.idx n k).2 i) ≠ 0 := by
  intro he
  apply h
  rw [prod_apply]
  split
  · exact prod_eq_zero (mem_univ i) he
  · rfl

lemma prod_select (e : κ ↪ ι)
    [DecidablePred fun i ↦ i ∈ Set.range e] :
    (l.select e).prod n (fun i ↦ M (e i)) =
      l.prod n (fun i ↦ if i ∈ Set.range e then M i else 1) := by
  classical
  ext j k
  rw [prod_apply, prod_apply]
  simp only [Matrix.ite_apply, Matrix.one_apply]
  rw [← Fintype.prod_subtype_mul_prod_subtype (· ∈ Set.range e)]
  simp only [ite_eq_left (Subtype.property (_ : {i // i ∈ Set.range e})),
    ite_eq_right (Subtype.property (_ : {i // i ∉ Set.range e})), Fintype.prod_ite_zero,
    prod_const_one, mul_ite, mul_one, mul_zero, ← ite_and]
  refine if_congr ?_ ?_ rfl
  · exact Prod.ext_iff.trans (and_congr_right fun _ ↦ funext_iff)
  · exact @Equiv.prod_comp _ _ _ _ (Subtype.fintype _) _ (Equiv.ofInjective e e.injective)
      (fun i ↦ M i ((l.idx n j).2 i) ((l.idx n k).2 i))

lemma prod_mem (S : Subsemiring R) (h : ∀ i j k, M i j k ∈ S) (j k : X n) :
    l.prod n M j k ∈ S := by
  rw [prod_apply]
  split
  · exact S.prod_mem fun _ _ ↦ h ..
  · exact S.zero_mem

end Prod

lemma prod_norm_le (n : ℕ+)
    (M : (i : ι) → Matrix (Fin (l.d n i)) (Fin (l.d n i)) ℂ)
    {R : Type*} [NormedField R] (e : ℂ ≃+* R) (j k : X n) :
    ‖e (l.prod n M j k)‖ ≤ ∏ i, ‖e (M i ((l.idx n j).2 i) ((l.idx n k).2 i))‖ := by
  rw [prod_apply]
  split
  · rw [map_prod, norm_prod]
  · rw [map_zero, norm_zero]
    exact prod_nonneg fun _ _ ↦ norm_nonneg _

lemma prod_norm_le_one (n : ℕ+)
    (M : (i : ι) → Matrix (Fin (l.d n i)) (Fin (l.d n i)) ℂ)
    {R : Type*} [NormedField R] (e : ℂ ≃+* R)
    (h : ∀ i j k, ‖e (M i j k)‖ ≤ 1) (j k : X n) :
    ‖e (l.prod n M j k)‖ ≤ 1 :=
  (l.prod_norm_le n M e j k).trans (prod_le_one₀ (fun _ _ ↦ norm_nonneg _) fun _ _ ↦ h ..)

@[expose] def jetInv (E : Geo) (K : NF) (P : ι → Pt) (p : Nat.Primes) : Tbl X X ℂ :=
  fun n ↦ l.prod n fun i ↦ (AG.jetMat E (l.d n i) K.field (P i) p)⁻¹

variable [AG.JetMatAPI] {E : Geo} {K : NF} {P : ι → Pt}
  (hP : ∀ i, P i ∈ ShaFiniteness.Defined E K.field) (p : Nat.Primes)
include hP

lemma jet_based :
    (l.jet E K P p).Based K :=
  .of_forall fun n ↦ l.prod_mem n _ K.field.toSubsemiring fun i ↦ AG.jetMat_mem (hP i) _ _

lemma jetInv_based :
    (l.jetInv E K P p).Based K :=
  .of_forall fun n ↦ l.prod_mem n _ K.field.toSubsemiring fun i ↦ AG.inv_jetMat_mem (hP i) _ _

lemma jet_fin (n : ℕ+) {q : Nat.Primes} (e : ℂ ≃+* Cp q) (j k : X n) :
    ‖e (l.jet E K P p n j k)‖ ≤ 1 :=
  l.prod_norm_le_one n _ e (fun i ↦ AG.jetMat_fin (hP i) _ _ e) j k

lemma jet_local (v : K.Pl) : (l.jet E K P p).Local v :=
  ⟨l.jet_based hP p, .of_forall fun n ↦ l.jet_fin hP p n _⟩

lemma jetInv_fin (n : ℕ+) (e : ℂ ≃+* Cp p) (j k : X n) :
    ‖e (l.jetInv E K P p n j k)‖ ≤ 1 :=
  l.prod_norm_le_one n _ e (fun i ↦ AG.inv_jetMat_fin (hP i) _ e) j k

lemma jetInv_local (v : K.Pl) : (l.jetInv E K P v.1).Local v :=
  ⟨l.jetInv_based hP _, .of_forall fun n ↦ l.jetInv_fin hP _ n _⟩

lemma jet_mul_jetInv (n : ℕ+) [DecidableEq (X n)] :
    l.jet E K P p n * l.jetInv E K P p n = 1 := by
  rw [jet, jetInv, prod_mul_prod, ← l.prod_one]
  congr 1
  funext i
  exact Matrix.mul_nonsing_inv _ (AG.isUnit_det_jetMat (hP i) _ _)

lemma jetInv_mul_jet (n : ℕ+) [DecidableEq (X n)] :
    l.jetInv E K P p n * l.jet E K P p n = 1 :=
  mul_eq_one_comm.mp (l.jet_mul_jetInv hP p n)

lemma jet_mulVec_injective (n : ℕ+) :
    Function.Injective (l.jet E K P p n).mulVec := by
  classical
  exact Function.LeftInverse.injective (g := (l.jetInv E K P p n).mulVec)
    fun _ ↦ by rw [Matrix.mulVec_mulVec, l.jetInv_mul_jet hP, Matrix.one_mulVec]

omit [Fintype κ] in
/-- A row test using fewer axes. On those axes one may also change jet
matrix choices for the same label. On the others arbitrary matrices work. -/
lemma ann_of_jet (e : κ → ι) {F : NF}
    (hF : ∀ i, P (e i) ∈ ShaFiniteness.Defined E F.field) (q : Nat.Primes)
    (D : LowerSet (Age κ)) (u : ℝ) (n : ℕ+) (x : X n → ℂ)
    (M : (i : ι) → Matrix (Fin (l.d n i)) (Fin (l.d n i)) ℂ)
    (hM : ∀ i, M (e i) = AG.jetMat E (l.d n (e i)) F.field (P (e i)) q)
    (h : ∀ j, (u, l.y n j ∘ e) ∈ D → (l.jet E K P p n).mulVec x j = 0) :
    ∀ j, (u, l.y n j ∘ e) ∈ D → (l.prod n M).mulVec x j = 0 := by
  classical
  intro j hj
  have hc : l.prod n M * l.jetInv E K P p n * l.jet E K P p n = l.prod n M := by
    rw [mul_assoc, l.jetInv_mul_jet hP, mul_one]
  rw [← hc, ← Matrix.mulVec_mulVec, jetInv, prod_mul_prod]
  refine sum_eq_zero fun k _ ↦ mul_eq_zero.mpr (or_iff_not_imp_left.mpr fun hne ↦ ?_)
  refine h k (D.lower ?_ hj)
  refine ⟨le_rfl,fun i ↦ l.y_le_y (le_of_not_gt fun hlt ↦ ?_)⟩
  apply l.factor_ne n _ hne (e i)
  rw [hM]
  exact AG.jetMat_flag (hF i) (hP _) _ _ _ hlt

lemma ann_jet {F : NF} (hF : ∀ i, P i ∈ ShaFiniteness.Defined E F.field) (q : Nat.Primes)
    (D : LowerSet (Age ι)) :
    l.ann (l.jet E K P p) D = l.ann (l.jet E F P q) D :=
  funext fun u ↦ funext fun n ↦ funext fun x ↦ propext
    ⟨l.ann_of_jet hP p id hF q D u n x _ (fun _ ↦ rfl),
      l.ann_of_jet hF q id hP p D u n x _ (fun _ ↦ rfl)⟩

lemma ann_jet_select (e : κ ↪ ι) (D : LowerSet (Age κ)) (u : ℝ) (n : ℕ+) (x : X n → ℂ)
    (h : ∀ j, (u, l.y n j ∘ e) ∈ D → (l.jet E K P p n).mulVec x j = 0) :
    (l.select e).ann ((l.select e).jet E K (P ∘ e) p) D u n x := by
  classical
  let M := fun i ↦ AG.jetMat E (l.d n i) K.field (P i) p
  change ∀ j, (u, l.y n j ∘ e) ∈ D → ((l.select e).prod n (fun i ↦ M (e i))).mulVec x j = 0
  rw [prod_select]
  exact l.ann_of_jet hP p e (fun i ↦ hP _) p D u n x _ (fun i ↦ ite_eq_left ⟨i,rfl⟩) h

end OAI.NumberTheory.BSD.C04.Layout

namespace OAI.NumberTheory.BSD.C04
open C02 Filter Finset RankCircuits RankCircuits.EC Real Topology

/-- log-depth penalty on `[0,a]`. -/
@[expose] def jetPenalty (a d : ℝ) : ℝ := d * log (exp 1 * a / d)

@[simp] lemma jetPenalty_zero (a : ℝ) : jetPenalty a 0 = 0 := zero_mul _

private lemma one_le_log_aux {a y : ℝ} (hy : 0 < y) (ha : y ≤ a) :
    1 ≤ log (exp 1 * a / y) :=
  (log_exp 1).symm.le.trans (log_le_log (exp_pos 1) ((le_div_iff₀ hy).mpr
    (mul_le_mul_of_nonneg_left ha (exp_pos 1).le)))

lemma jetPenalty_nonneg {a y : ℝ} (hy : 0 ≤ y) (ha : y ≤ a) :
    0 ≤ jetPenalty a y := by
  rcases hy.eq_or_lt with rfl|hy
  · exact (jetPenalty_zero _).ge
  · exact mul_nonneg hy.le (zero_le_one.trans (one_le_log_aux hy ha))

lemma jetPenalty_mono {a x y : ℝ} (hx : 0 ≤ x) (hxy : x ≤ y) (ha : y ≤ a) :
    jetPenalty a x ≤ jetPenalty a y := by
  rcases hx.eq_or_lt with rfl|hx
  · exact (jetPenalty_zero _).le.trans (jetPenalty_nonneg hxy ha)
  have hy := hx.trans_le hxy
  have ha₀ := hy.trans_le ha
  have hl := mul_le_mul_of_nonneg_left (log_le_sub_one_of_pos (div_pos hy hx)) hx.le
  rw [mul_sub, mul_div_cancel₀ _ hx.ne', mul_one] at hl
  rw [jetPenalty, jetPenalty, ← div_mul_div_cancel₀ hy.ne',
    log_mul (by positivity) (by positivity), mul_add]
  apply add_le_of_le_sub_left
  rw [← sub_mul]
  exact hl.trans (le_mul_of_one_le_right (sub_nonneg.mpr hxy) (one_le_log_aux hy ha))

lemma jetPenalty_scale (a d : ℝ) {c : ℝ} (hc : c ≠ 0) :
    jetPenalty (c*a) (c*d) = c * jetPenalty a d := by
  rw [jetPenalty, jetPenalty, mul_left_comm (exp _), mul_div_mul_left _ _ hc, mul_assoc]

/-- Width loss to use jet matrices through the indicated depths. -/
@[expose] def jetShift (E : Geo) {ι : Type} [Fintype ι] (a : ι → ℝ) (P : ι → Pt)
    (d : ι → ℝ) : ℝ :=
  ∑ i, (a i * ShaFiniteness.height E (P i) + AG.jetCost E * jetPenalty (a i) (d i))

namespace Layout

variable {s : Scale} {X : Coord s} {ι : Type} {a : ι → ℝ} (l : Layout X a)

lemma tendsto_d_atTop (i : ι) : Tendsto (fun n ↦ l.d n i) divF atTop :=
  (tendsto_natCast_atTop_iff (R := ℝ)).mp
    (((l.tendsto i).pos_mul_atTop (l.pos i) tendsto_real).congr
      (fun n ↦ div_mul_cancel₀ _ (by positivity)))

private def charge (E : Geo) (K : NF) (P : ι → Pt) (d : ι → ℝ) (p : Nat.Primes)
    (i : ι) (n : ℕ+) : ℝ :=
  let m : ℝ := l.d n i
  m * (ShaFiniteness.height E (P i) + AG.jetCost E * jetPenalty (a i) (d i) / a i
    + AG.jetErr E K.field p (l.d n i) / m)

variable [AG.JetMatAPI] {E : Geo} {K : NF} {P : ι → Pt}
  (hP : ∀ i, P i ∈ ShaFiniteness.Defined E K.field) (p : Nat.Primes)
  {d : ι → ℝ} (hd : 0 ≤ d) (ha : d ≤ a)

private lemma charge_lim (i : ι) :
    Tendsto (fun n ↦ l.charge E K P d p i n / n) divF
      (𝓝 (a i * ShaFiniteness.height E (P i) + AG.jetCost E * jetPenalty (a i) (d i))) := by
  have h := (l.tendsto i).mul (((AG.jetErr_lim E K.field p).comp
    (l.tendsto_d_atTop i)).const_add
      (ShaFiniteness.height E (P i) + AG.jetCost E * jetPenalty (a i) (d i) / a i))
  rw [add_zero, mul_add, mul_div_cancel₀ _ (l.pos i).ne'] at h
  exact h.congr fun _ ↦ (mul_div_right_comm ..).symm

include hP ha

private lemma charge_arch (n : ℕ+) (j : X n) (hy : l.y n j ≤ d) (i : ι)
    (k : Fin (l.d n i)) (σ : ℂ ≃+* ℂ) :
    ‖σ (AG.jetMat E (l.d n i) K.field (P i) p ((l.idx n j).2 i) k)‖ ≤
      exp (l.charge E K P d p i n) := by
  have : NeZero (l.d n i) := ⟨(l.pos_d n j i).ne'⟩
  have hm : (0 : ℝ) < l.d n i := Nat.cast_pos.mpr (l.pos_d n j i)
  have hc := div_pos hm (l.pos i)
  have hc' := div_mul_cancel₀ (l.d n i : ℝ) (l.pos i).ne'
  have hle : ((l.idx n j).2 i : ℝ) ≤ (l.d n i : ℝ) / a i * d i := by
    refine le_trans (le_add_of_nonneg_right (show (0 : ℝ) ≤ 1/2 by norm_num)) ?_
    rw [div_mul_eq_mul_div, mul_comm _ (d i)]
    exact (le_div_iff₀' (l.pos i)).mpr ((div_le_iff₀ hm).mp (hy i))
  have hl := jetPenalty_mono (Nat.cast_nonneg _) hle
    (mul_le_mul_of_nonneg_left (ha i) hc.le)
  rw [jetPenalty_scale _ _ hc.ne', hc'] at hl
  refine ((AG.jetMat_spec (hP i) _ p).arch σ _ _).trans (exp_le_exp.mpr ?_)
  dsimp only [charge]
  rw [mul_add, mul_div_cancel₀ _ hm.ne', mul_add, mul_div_assoc',
    mul_div_right_comm _ _ (a i), mul_left_comm _ (AG.jetCost E), mul_assoc (AG.jetCost E)]
  exact add_le_add_left (add_le_add_right
    (mul_le_mul_of_nonneg_left hl (AG.jetCost_nonneg E)) _) _

variable [Fintype ι]

lemma jet_arch {ε : ℝ} (hε : 0 < ε) :
    ∀ᶠ n in divF, ∀ j, l.y n j ≤ d → ∀ k, ∀ σ : ℂ ≃+* ℂ,
      ‖σ (l.jet E K P p n j k)‖ ≤ exp ((jetShift E a P d + ε) * n) := by
  have hc : Tendsto (fun n ↦ (∑ i, l.charge E K P d p i n) / n) divF
      (𝓝 (jetShift E a P d)) :=
    (tendsto_finsetSum _ (fun i _ ↦ l.charge_lim (K := K) p i)).congr
      fun _ ↦ (sum_div ..).symm
  filter_upwards [hc.eventually (ge_mem_nhds (lt_add_of_pos_right _ hε))] with n hn
  intro j hj k σ
  refine (l.prod_norm_le _ _ σ j k).trans ?_
  refine (prod_le_prod₀ (fun _ _ ↦ norm_nonneg _) (fun i _ ↦
    l.charge_arch hP p ha n j hj i _ σ)).trans ?_
  rw [← exp_sum]
  exact exp_le_exp.mpr ((div_le_iff₀ (by positivity)).mp hn)

include hd l in
lemma jetShift_nonneg : 0 ≤ jetShift E a P d :=
  sum_nonneg fun i _ ↦ add_nonneg
    (mul_nonneg (l.pos i).le (ShaFiniteness.height_nonneg (ShaFiniteness.Defined.algebraic _ (hP i))))
    (mul_nonneg (AG.jetCost_nonneg _) (jetPenalty_nonneg (hd i) (ha i)))

omit ha in
lemma jet_intg : (l.jet E K P p).Intg K := by
  refine ⟨l.jet_based hP p, (l.jet_based hP p).mono ?_⟩
  intro n hn j k
  let x : K := ⟨_, hn j k⟩
  suffices hx : IsIntegral ℤ x from hx.map K.field.val
  refine integral_of_fin fun q σ ↦ ?_
  let v : K.Pl := ⟨q,σ⟩
  change ‖v.2 x‖ ≤ 1
  rw [← v.lift_coe]
  exact l.jet_fin hP p n _ j k

omit ha in
lemma jet_price : (l.jet E K P p).Price K (jetShift E a P a) :=
  ⟨l.jet_intg hP p, l.jetShift_nonneg hP (fun i ↦ (l.pos i).le) le_rfl,
    fun _ hε ↦ (l.jet_arch hP p le_rfl hε).mono fun _ hn j ↦
      hn j fun i ↦ (l.y_mem _ _ i).2.le⟩

include hd in
lemma price_mask_jet :
    ((Tbl.diag X ℂ (fun n j ↦ l.y n j ≤ d)).mul (l.jet E K P p)).Price K
      (jetShift E a P d) := by
  classical
  refine ⟨(Tbl.price_diag K _).intg.mul (l.jet_intg hP p),
    l.jetShift_nonneg hP hd ha,
    fun ε hε ↦ (l.jet_arch hP p ha hε).mono fun n hn j k σ ↦ ?_⟩
  rw [Tbl.diag_mul_apply]
  split
  · exact hn _ ‹_› _ _
  · rw [map_zero,norm_zero]
    exact (exp_pos _).le

end Layout
end OAI.NumberTheory.BSD.C04
