module

public import OAI.MathematicalPhysics.VacuumCollapse.SmoothBranching.ADS.Null.APISlotsCuts
public import OAI.MathematicalPhysics.VacuumCollapse.SmoothBranching.ADS.Action.APIMirrorOK
public import OAI.MathematicalPhysics.VacuumCollapse.SmoothBranching.ADS.RM.BaseAPI
public import OAI.MathematicalPhysics.VacuumCollapse.SmoothBranching.ADS.Action.APIAlgebraSymmetry
import OAI.MathematicalPhysics.VacuumCollapse.SmoothBranching.ADS.Action.Pack

/-!
# Cutting: dyadic algebra on state variables

Proofs of the support, symmetry and partition properties of the
state filters. These are exact identities.

* We use the finite degree shift of a reflection to show that the
  reflection symmetrization preserves sharp localization, up to a
  bounded degree padding.
* We check that averaging over just the wall reflection already
  ensures commutation with the other reflection: the product is
  spatial parity with a constant fiber map.
-/

namespace OAI.MathematicalPhysics.VacuumCollapse.SmoothBranching.ADS.Null.Cutting

set_option autoImplicit false

noncomputable section

open scoped Extensions.Matrix

open Micro Ultra RM Action Years
open scoped ContDiff Matrix

/-! ## Scalar profiles -/

theorem low_neg (x : ℝ) : bumpLow (-x) = bumpLow x := by
  simp only [bumpLow, neg_sq]

theorem lo_one {x : ℝ} (h : |x| ≤ 1) : bumpLow x = 1 := by
  apply Real.smoothTransition.one_of_one_le
  linarith only [sq_le_sq.mpr (show |x| ≤ |(1 : ℝ)| by simpa using h)]

theorem lo_zero {x : ℝ} (h : 2 ≤ |x|) : bumpLow x = 0 := by
  apply Real.smoothTransition.zero_of_nonpos
  linarith only [sq_le_sq.mpr (show |(2 : ℝ)| ≤ |x| by simpa using h)]

theorem lo_mem (x : ℝ) : bumpLow x ∈ Set.Icc 0 1 :=
  ⟨Real.smoothTransition.nonneg _, Real.smoothTransition.le_one _⟩

theorem hi_norm (x : ℝ) : |1 - bumpLow x| ≤ 1 := by
  obtain ⟨h, g⟩ := lo_mem x
  rw [abs_of_nonneg (sub_nonneg.mpr g)]
  exact sub_le_self _ h

theorem lo_smooth : ContDiff ℝ ∞ bumpLow :=
  Real.smoothTransition.contDiff.comp
    (contDiff_const.sub (contDiff_id.pow 2))

theorem band_smooth : ContDiff ℝ ∞ bumpBand :=
  lo_smooth.sub (lo_smooth.comp (contDiff_const.mul contDiff_id))

theorem abs_diff_low (x y : ℝ) : |bumpLow x - bumpLow y| ≤ 1 := by
  rw [abs_sub_le_iff]
  exact ⟨(sub_le_self _ (lo_mem y).1).trans (lo_mem x).2,
         (sub_le_self _ (lo_mem x).1).trans (lo_mem y).2⟩

theorem band_mem (x : ℝ) : bumpBand x ∈ Set.Icc 0 1 := by
  refine ⟨sub_nonneg.mpr ?_, le_trans (le_abs_self _) (abs_diff_low ..)⟩
  rcases le_total |x| 1 with h|h
  · rw [lo_one h]
    exact (lo_mem _).2
  · rw [lo_zero (by rw [abs_mul, abs_of_pos zero_lt_two]; linarith)]
    exact (lo_mem _).1

theorem band_support {p x : ℝ} (hp : 0 < p) (hne : bumpBand (x / p) ≠ 0) :
    |x| ∈ Set.Ioo (p / 2) (2 * p) := by
  unfold bumpBand at hne
  constructor
  · by_contra! h
    apply hne
    rw [lo_one, lo_one, sub_self]
    · rw [abs_mul, abs_of_pos zero_lt_two, abs_div, abs_of_pos hp, ← mul_div_assoc, div_le_iff₀ hp]
      linarith only [h]
    · rw [abs_div, abs_of_pos hp, div_le_iff₀ hp]
      linarith only [hp, h]
  · by_contra! h
    have a : 2 ≤ |x / p| := by rwa [abs_div, abs_of_pos hp, le_div_iff₀ hp]
    apply hne
    rw [lo_zero a, lo_zero, sub_self]
    rw [abs_mul, abs_of_pos zero_lt_two]
    linarith only [a]

theorem vent_one {x : ℝ} (h : x ∈ Set.Icc (1 / 2 ^ 30) (2 ^ 30)) :
    ventProfile x = 1 := by
  rw [ventProfile, lo_one, lo_zero, sub_zero]
  · exact le_abs.mpr (.inl (by linarith only [h.1]))
  · rw [abs_le]
    constructor <;> linarith only [h.1, h.2]

public theorem vent_support {p x : ℝ} (hp : 0 < p)
    (hne : ventProfile (x / p) ≠ 0) :
    |x| ∈ Set.Ioo (p / 2 ^ 31) (2 ^ 31 * p) := by
  unfold ventProfile at hne
  constructor
  · by_contra! h
    have a : |x / p| ≤ 1 / 2 ^ 31 := by
      rw [abs_div, abs_of_pos hp, div_le_iff₀ hp]; linarith only [h]
    apply hne
    rw [lo_one, lo_one, sub_self]
    · rw [abs_mul, abs_pow, abs_of_pos (zero_lt_two' ℝ)]
      linarith only [a]
    · rw [abs_div, abs_pow, abs_of_pos (zero_lt_two' ℝ)]
      linarith only [a]
  · by_contra! h
    have a : 2 ^ 31 ≤ |x / p| := by rwa [abs_div, abs_of_pos hp, le_div_iff₀ hp]
    apply hne
    rw [lo_zero, lo_zero, sub_self]
    · rw [abs_mul, abs_pow, abs_of_pos (zero_lt_two' ℝ)]
      linarith only [a]
    · rw [abs_div, abs_pow, abs_of_pos (zero_lt_two' ℝ)]
      linarith only [a]

/-! ## Dyads -/

theorem telescoping (x : ℝ) (n : ℕ) :
    ∑ i ∈ Finset.range n, bumpBand (x / 2 ^ i) =
      bumpLow (2 * (x / 2 ^ n)) - bumpLow (2 * x) := by
  convert Finset.sum_range_sub (fun i => bumpLow (2 * (x / 2 ^ i))) n using 1
  · refine Finset.sum_congr rfl fun i _ => ?_
    rw [bumpBand, pow_succ, ← div_div, mul_div_cancel₀ _ (zero_lt_two' ℝ).ne']
  · rw [pow_zero, div_one]

section
variable [Request] [Design] [Moment]

theorem threshold_one : 1 ≤ m ^ (-10 : ℝ) :=
  Real.one_le_rpow_of_pos_of_le_one_of_nonpos m_pos
    (m_lt_M.trans (M_lt_h.trans (h_lt_d.trans d_lt_one))).le (by norm_num)

theorem count_le : (dyadCount : ℝ) ≤ Real.log (m ^ (-10 : ℝ)) / Real.log 2 + 1 := by
  rw [dyadCount, Nat.cast_add, Nat.cast_one]
  exact add_le_add_left (Nat.floor_le (div_nonneg
    (Real.log_nonneg threshold_one) (Real.log_pos one_lt_two).le)) 1

theorem ov_size :
    m ^ (-10 : ℝ) < overflow ∧ overflow ≤ 2 * m ^ (-10 : ℝ) := by
  have a : 0 < m ^ (-10 : ℝ) := zero_lt_one.trans_le threshold_one
  have b : 0 < overflow := pow_pos zero_lt_two _
  have c := Real.log_pos one_lt_two
  rw [← Real.log_lt_log_iff a b, ← Real.log_le_log_iff b (mul_pos zero_lt_two a),
    Real.log_mul zero_lt_two.ne' a.ne', overflow, Real.log_pow]
  constructor
  · rw [← div_lt_iff₀ c, dyadCount, Nat.cast_add, Nat.cast_one]; exact Nat.lt_floor_add_one _
  · linarith only [(le_div_iff₀ c).mp (sub_le_iff_le_add.mpr count_le)]

theorem dy_size {p : ℝ} (hp : p ∈ dyads) :
    1 ≤ p ∧ p ≤ m ^ (-10 : ℝ) := by
  obtain ⟨i, hi, rfl⟩ := Finset.mem_image.mp hp
  have h : (2 : ℝ) ^ i * 2 ≤ overflow := by
    rw [← pow_succ]
    exact pow_le_pow_right₀ one_le_two (Finset.mem_range.mp hi)
  exact ⟨one_le_pow₀ one_le_two, by linarith only [h, ov_size.2]⟩

theorem dy_ov : overflow ∉ dyads :=
  fun h => ov_size.1.not_ge (dy_size h).2

theorem dy_one : (1 : ℝ) ∈ dyads :=
  Finset.mem_image.mpr ⟨0, Finset.mem_range.mpr (Nat.succ_pos _), pow_zero _⟩

theorem all_size {p : ℝ} (hp : p ∈ allBands) : 1 ≤ p ∧ p ≤ overflow := by
  rcases Finset.mem_insert.mp hp with rfl | h
  · exact ⟨one_le_pow₀ one_le_two, le_rfl⟩
  exact ⟨(dy_size h).1, (dy_size h).2.trans ov_size.1.le⟩

theorem dy_sum {l : ℝ} (hl : 1 ≤ l) :
    ∑ p ∈ dyads, bumpBand (l / p) = bumpLow (2 * l / overflow) := by
  rw [dyads, Finset.sum_image, telescoping, overflow, mul_div_assoc, lo_zero
      (x := 2 * l) ((by linarith only [hl] : 2 ≤ 2 * l).trans (le_abs_self _)), sub_zero]
  exact (pow_right_strictMono₀ one_lt_two).injective.injOn

theorem top_eq {p : ℝ} (hp : p ∈ dyads) : cutTop p = cut p :=
  ite_eq_right (by rintro rfl; exact dy_ov hp)

end

section
variable [Request] [Design] [Scene]

theorem huge : Huge 0 m⁻¹ := by
  intro x hx
  obtain ⟨a, ha⟩ := std_zero_iff.mp hx
  filter_upwards [ha, log_infinite a] with _ he h
  rw [he]
  have h' : a ≤ Real.log m⁻¹ := by
    rw [Real.log_inv]
    exact h.trans (neg_le_neg (Real.log_le_log m_pos
      (m_lt_M.trans (M_lt_h.trans h_lt_d)).le))
  exact h'.trans_lt ((Real.log_le_sub_one_of_pos (inv_pos.mpr m_pos)).trans_lt
    (sub_lt_self _ zero_lt_one))

theorem card : (↑dyads.card + 1) ≲[faint] 1 := by
  refine .trans (faint.of_bound (.trans ?_ (.const_mul (10 / Real.log 2 + 2) .rfl)))
    huge.log_subpow
  refine .of_le (.of_forall (add_nonneg (Nat.cast_nonneg _) zero_le_one)) ?_
  filter_upwards [huge.log.one_lt] with _ h
  have hdy : dyads.card ≤ dyadCount :=
    Finset.card_image_le.trans (Finset.card_range dyadCount).le
  apply le_trans (add_le_add_left ((Nat.cast_le.mpr hdy).trans count_le) 1)
  rw [Real.log_rpow m_pos, add_mul, div_mul_eq_mul_div]
  rw [Real.log_inv, mul_neg, neg_mul, add_assoc]
  rw [Real.log_inv] at h
  exact add_le_add le_rfl (by linarith only [h])

public theorem provideDyad : DyadAPI where
  allBands_card := by
    have h [UIdx] : allBands.card = dyads.card + 1 :=
      Finset.card_insert_of_notMem dy_ov
    simp only [h, Nat.cast_add, Nat.cast_one]
    exact card
  dyads_card := .trans (faint.of_bound (.of_le (.of_forall (Nat.cast_nonneg _))
      (.of_forall (le_add_of_nonneg_right zero_le_one)))) card

scoped[OAI.MathematicalPhysics.VacuumCollapse.SmoothBranching.Assembly.Main] attribute [instance] SmoothBranching.ADS.Null.Cutting.provideDyad

end

/-! ## Double reflection

Acting by both reflections amounts to spatial parity and a constant
fiber map. This preserves each frequency individually. -/

open scoped Matrix.Norms.Elementwise
open scoped FastInstances FastInstances.Elementwise
sb_fix_matrix

open Reflection

abbrev Idx := CIdx × Ix.State

local notation "W" => reflectState wall
local notation "R" => reflectState inversion

def sign (x : State) : State :=
  ((-x.1.1, -x.1.2.1, x.1.2.2), -x.2)

def cross := Pack.matrix Pack.state Pack.state sign

set_option backward.isDefEq.respectTransparency.types false in
theorem inversion_eq (q x) : viaState inversion q x = sign (viaState wall q x) := by
  simp only [viaState, viaPhase, viaConn, connSign, sign, one_smul,
    neg_smul, neg_neg]

theorem cross_mat [ReflectionAPI] (q) :
    viaStateMat inversion q * viaStateMat wall (inversion.space q) = cross := by
  rw [viaStateMat, viaStateMat,
    ← Pack.matrix_comp _ _ _ ((ReflectionAPI.viaState_unit inversion).lin q)]
  refine congrArg (Pack.matrix _ _) (funext fun x => ?_)
  rw [Function.comp_apply, inversion_eq,
    (ReflectionAPI.viaState_unit wall).inv]

theorem cross_map (x) : wall.map (inversion.map x) = ESU.opposite x :=
  Prod.ext rfl (show -(x.2⁻¹)⁻¹ = -x.2 from congrArg Neg.neg (inv_inv _))

section
variable [Period] [BaseAPI] [ReflectionAPI] [MirrorOK]

theorem cross_ap {x f} (h : CRep (I := Ix.State) x f) :
    R (W x) = MatOp.mmul (fun _ => cross) (oppositeOp x) := by
  have h₁ := MirrorOK.state.rep inversion (MirrorOK.state.rep wall h)
  have h₂ := h.opposite.mat (F := fun _ => cross) (fun _ => rfl)
    (MeasureTheory.memLp_const _)
  rw [matrixOp_const] at h₂
  refine h₁.coeff_eq.symm.trans (Eq.trans ?_ h₂.coeff_eq)
  refine congrArg coeff (funext fun y => ?_)
  rw [cross_map, Matrix.mulVec_mulVec]
  rw [show (inversion.map y).2 = inversion.space y.2 from rfl, cross_mat]

theorem cross_support {j i : Idx} (h : (R ⊚ W).get j i ≠ 0) : j.1 = i.1 := by
  contrapose! h
  have hi := CRep.to_fn ((FinSupp.unit i).fits 1)
  rw [MatOp.mul_get, ← MatOp.ap_unit, cross_ap hi, oppositeOp_diag]
  rw [← Prod.eta j, MatOp.mmul_ap]
  refine Finset.sum_eq_zero fun k _ => ?_
  rw [MatOp.diag_ap, unit_apply, ite_eq_right (fun (he : (j.1, k) = i) => h (by rw [← he])),
    mul_zero, mul_zero]

end

/-! ## Algebra of the cut operator -/

abbrev Mask := ℝ → ℝ → ℝ

section
variable [Period]

def plain (f : Mask) : MatOp Idx Idx :=
  MatOp.diag fun i => f (lam i.1) (tau i.1.1)

theorem plain_row (f) : (plain f).RowFin := MatOp.RowFin.diag _

theorem plain_ap (f x i) :
    plain f x i = f (lam i.1) (tau i.1.1) * x i :=
  MatOp.diag_ap _ _ _

theorem plain_dag (f) : (plain f)† = plain f := by
  rw [plain, MatOp.dag_diag]
  congr 1
  ext i
  simp

variable [MirrorOK]

theorem cut_ap (f x) :
    cutOp f x = (2 : ℂ)⁻¹ • (plain f x + W (plain f (W x))) := by
  change ((2 : ℂ)⁻¹ • (plain f + W ⊚ plain f ⊚ W)) x = _
  rw [MatOp.smul_ap, MatOp.add_ap, (MirrorOK.state.rowFin _).mul_ap,
    (plain_row _).mul_ap]

theorem cut_row (f) : (cutOp f).RowFin := by
  have hw := MirrorOK.state.rowFin wall
  exact ((plain_row f).add (hw.mul ((plain_row f).mul hw))).smul _

theorem cut_dag (f) : (cutOp f)† = cutOp f := by
  show ((2 : ℂ)⁻¹ • (plain f + W ⊚ plain f ⊚ W))† = _
  rw [MatOp.dag_smul, map_inv₀, map_ofNat, MatOp.dag_add, MatOp.dag_mul,
    MatOp.dag_mul, plain_dag, MirrorOK.state.dag, (MirrorOK.state.rowFin _).mul_assoc]
  rfl

section
variable [BaseAPI] [ReflectionAPI]

theorem plain_comm_cross (f) :
    (R ⊚ W) ⊚ plain f = plain f ⊚ (R ⊚ W) := by
  refine MatOp.ext fun j i => ?_
  rw [plain, MatOp.mul_diag_get, MatOp.diag_mul_get]
  by_cases h : (R ⊚ W).get j i = 0
  · rw [h, zero_mul, mul_zero]
  rw [cross_support h, mul_comm]

theorem cut_ap_alt (f) (r : Reflection) (x) :
    cutOp f x =
    (2 : ℂ)⁻¹ • (plain f x + reflectState r (plain f (reflectState r x))) := by
  rw [cut_ap]
  cases r
  · rfl
  · have he := congrArg (fun A : MatOp Idx Idx => A (W x)) (plain_comm_cross f)
    have h := MirrorOK.state
    rw [((h.rowFin _).mul (h.rowFin _)).mul_ap, (h.rowFin _).mul_ap, (plain_row _).mul_ap,
      (h.rowFin _).mul_ap, h.inv] at he
    rw [← he, h.inv]

theorem mirror (f r) : cutOp f ⊚ reflectState r = reflectState r ⊚ cutOp f := by
  refine MatOp.ext fun j i => ?_
  have h (x) : cutOp f (reflectState r x) = reflectState r (cutOp f x) := by
    rw [cut_ap_alt f r, cut_ap_alt f r, map_smul, map_add, MirrorOK.state.inv,
      MirrorOK.state.inv, add_comm]
  rw [MatOp.mul_get, MatOp.mul_get, ← MatOp.ap_unit, ← MatOp.ap_unit, h]

end

variable {f : Mask}

theorem bar_ap (he : ∀ l t, f l (-t) = f l t) (x) :
    cutOp f (cbar x) = cbar (cutOp f x) := by
  have a (y) : cbar (plain f y) = plain f (cbar y) := by
    funext i
    simp only [cbar_apply, barOp_apply, plain_ap, map_mul, Complex.conj_ofReal,
      lam, lamAt, slam, tau_neg, neg_sq, deg_sbarIdx, he]
    exact mul_left_comm _ _ _
  rw [cut_ap, cut_ap, map_smulₛₗ, map_inv₀, map_ofNat, map_add, a,
    MirrorOK.state.cbar_ap, a, MirrorOK.state.cbar_ap]

theorem bar [BaseAPI] (he : ∀ l t, f l (-t) = f l t) :
    cbarMat (cutOp f) = cutOp f := by
  have h (x) : (cbarMat (cutOp f)) (cbar x) = cbar (cutOp f x) := by
    rw [cbarMat, cbar]
    exact Signed.bars_ap_bar _ _ (.of_rowFin (cut_row _))
  refine MatOp.ext fun j i => ?_
  change (cbarMat (cutOp f)).col i j = (cutOp f).col i j
  rw [← MatOp.ap_unit, ← MatOp.ap_unit, ← cbar_cbar (unit i), h, ← bar_ap he]

theorem cut_mbd (hb : ∀ l t, |f l t| ≤ 1) : MBd 1 1 (cutOp f) 1 := by
  have h : MBd 1 1 (plain f) 1 := by
    refine MBd.diag zero_le_one fun i => ?_
    rw [Complex.norm_real, Real.norm_eq_abs]
    change 1 * _ ≤ 1 * 1
    rw [one_mul, one_mul]
    apply hb
  have w := MirrorOK.state.mbd wall
  have g := (h.add (w.mul (h.mul w))).smul (2 : ℂ)⁻¹
  rw [norm_inv, Complex.norm_ofNat, one_mul, one_mul, one_add_one_eq_two,
    inv_mul_cancel₀ (by norm_num)] at g
  exact g

end

/-! ## Intermediate frequency support -/

structure Touch (i k : Idx) : Prop where
  time : i.1.1 = k.1.1
  deg : |slam i.1.2 - slam k.1.2| ≤ 6

variable {i j k : Idx}

theorem Touch.refl (i) : Touch i i :=
  ⟨rfl, by rw [sub_self, abs_zero]; norm_num⟩

theorem Touch.symm (h : Touch i k) : Touch k i :=
  ⟨h.time.symm, by rw [abs_sub_comm]; exact h.deg⟩

theorem Touch.lam_le [Period] (h : Touch i k) : lam i.1 ≤ lam k.1 + 6 := by
  refine le_of_sq_le_sq ?_ (by have := lam_pos k.1; positivity)
  rw [lam_sq, h.time, add_sq, lam_sq]
  have hd : slam i.1.2 ≤ slam k.1.2 + 6 := sub_le_iff_le_add'.mp (le_of_abs_le h.deg)
  linarith only [pow_le_pow_left₀ (slam_pos _).le hd 2, slam_le_lam k.1]

/-- A ratio-loss estimate, useful even near frequency zero. -/
theorem Touch.ratio [Period] (h : Touch i k) : lam i.1 ≤ 8 * lam k.1 := by
  linarith only [h.lam_le, one_le_lam k.1]

theorem wall_touch [MirrorOK] (h : (reflectState wall).get i k ≠ 0) : Touch i k := by
  obtain ⟨a, b, c⟩ := MirrorOK.state.support wall h
  refine ⟨a, ?_⟩
  rw [slam, slam, add_sub_add_right_eq_sub, abs_sub_le_iff, sub_le_iff_le_add', sub_le_iff_le_add']
  exact ⟨by exact_mod_cast b, by exact_mod_cast c⟩

section
variable [Period] [MirrorOK] {f g : Mask}

/-- For each matrix entry, dependence on the profile is only through
frequencies within reach of one reflection from both row and column. -/
theorem agree (ha : ∀ k : Idx, Touch i k → Touch j k →
    f (lam k.1) (tau k.1.1) = g (lam k.1) (tau k.1.1)) :
    (cutOp f).get j i = (cutOp g).get j i := by
  change (cutOp f).col i j = (cutOp g).col i j
  rw [← MatOp.ap_unit, ← MatOp.ap_unit, cut_ap, cut_ap, Pi.smul_apply,
    Pi.smul_apply, Pi.add_apply, Pi.add_apply, plain_ap, plain_ap, MatOp.ap_unit]
  refine congrArg ((2 : ℂ)⁻¹ • ·) (congrArg₂ (· + ·) ?_ ?_)
  · rw [unit_apply]
    split_ifs with h
    · subst i
      rw [ha j (.refl _) (.refl _)]
    · rw [mul_zero, mul_zero]
  · rw [← sub_eq_zero, ← Pi.sub_apply, ← map_sub]
    by_contra hn
    obtain ⟨k, hk, hk'⟩ := exists_of_ap_ne hn
    apply hk'
    rw [Pi.sub_apply, plain_ap, plain_ap]
    by_cases e : (reflectState wall).col i k = 0
    · rw [e, mul_zero, mul_zero, sub_self]
    · have t : Touch k i := wall_touch e
      rw [ha k t.symm (wall_touch hk), sub_self]

theorem support (h : (cutOp f).get j i ≠ 0) :
    ∃ k : Idx, Touch i k ∧ Touch j k ∧ f (lam k.1) (tau k.1.1) ≠ 0 := by
  contrapose! h
  rw [agree (g := fun _ _ => 0) h]
  have hz (x) : plain (fun _ _ => 0) x = 0 := funext fun i => by
    rw [plain_ap, Complex.ofReal_zero, zero_mul, Pi.zero_apply]
  change (cutOp _).col i j = 0
  rw [← MatOp.ap_unit, cut_ap, hz, hz, map_zero, add_zero, smul_zero, Pi.zero_apply]

theorem plateau (ha : ∀ k : Idx, Touch i k → Touch j k →
    f (lam k.1) (tau k.1.1) = 1) :
    (cutOp f).get j i = unit i j := by
  rw [agree (g := fun _ _ => 1) ha]
  have hn (x) : plain (fun _ _ => 1) x = x := funext fun _ => by
    rw [plain_ap, Complex.ofReal_one, one_mul]
  change (cutOp _).col i j = unit i j
  rw [← MatOp.ap_unit, cut_ap, hn, hn, MirrorOK.state.inv, ← two_smul ℂ,
    inv_smul_smul₀ (by norm_num)]

theorem laws [BaseAPI] [ReflectionAPI] (hb : ∀ l t, |f l t| ≤ 1)
    (he : ∀ l t, f l (-t) = f l t) : CutLaws (cutOp f) where
  rowFin := cut_row f
  colFin := by rw [← cut_dag]; exact cut_row f
  dag := cut_dag f
  symm h := by rw [← cut_dag, MatOp.dag_get]; exact (map_ne_zero _).mpr h
  mbd := cut_mbd hb
  bar := bar he
  bar_ap := bar_ap he
  mirror := mirror _ _
  mirror_all := mirror _
  time h := by
    obtain ⟨_, hi, hj, -⟩ := support h
    exact hj.time.trans hi.time.symm
  gap h := by
    obtain ⟨_, hi, hj, -⟩ := support h
    rw [show (12 : ℝ) = 6 + 6 by norm_num]
    exact (abs_sub_le _ _ _).trans (add_le_add hj.deg hi.symm.deg)
  gap_lam h := by
    obtain ⟨_, hi, hj, -⟩ := support h
    rw [abs_sub_le_iff]
    constructor
    · linarith only [hj.lam_le, hi.symm.lam_le]
    · linarith only [hi.lam_le, hj.symm.lam_le]

end

theorem rect [Period] [BaseAPI] {X} (h : CutLaws X) {B : ℝ}
    (hb : ∀ {j i}, X.get j i ≠ 0 → lam i.1 ≤ B) : RectFin X where
  cols := (finite_full_le B).subset fun _ ⟨_, he⟩ => hb he
  rows := (finite_full_le B).subset fun _ ⟨_, he⟩ => hb (h.symm he)

section
variable [Period] [MirrorOK] {f : Mask} {p : ℝ}

theorem high (h : CutLaws (cutOp f))
    (hf : ∀ {l t}, 0 < l → f l t ≠ 0 → p / 2 ≤ l) :
    HighCut p (cutOp f) where
  toCutLaws := h
  lower he := by
    obtain ⟨k, hi, -, hk⟩ := support he
    linarith only [hf (lam_pos k.1) hk, hi.symm.ratio]
  lower' he := by
    obtain ⟨k, hi, -, hk⟩ := support he
    linarith only [hf (lam_pos k.1) hk, hi.symm.lam_le]

theorem thin [BaseAPI] (hp : 0 < p) (h : CutLaws (cutOp f))
    (hf : ∀ {l t}, f l t ≠ 0 → bumpBand (l / p) ≠ 0) :
    ThinCut p (cutOp f) := by
  have hf' {l t} (hl : 0 < l) (ht : f l t ≠ 0) : l ∈ Set.Ioo (p / 2) (2 * p) :=
    abs_of_pos hl ▸ band_support hp (hf ht)
  have hu {j i} (he : (cutOp f).get j i ≠ 0) : lam i.1 ≤ 16 * p := by
    obtain ⟨k, hi, -, hk⟩ := support he
    linarith only [(hf' (lam_pos _) hk).2, hi.ratio]
  refine
    { high h (fun hl ht => (hf' hl ht).1.le) with
      upper := hu, upper' := ?_, time_le := ?_, finite := rect h hu }
  · intro j i he
    obtain ⟨k, hi, -, hk⟩ := support he
    exact hi.lam_le.trans (add_le_add_left (hf' (lam_pos _) hk).2.le _)
  · intro j i he
    obtain ⟨k, hi, -, hk⟩ := support he
    rw [hi.time]
    exact (abs_tau_le _).trans ((tlam_le_lam k.1).trans (hf' (lam_pos _) hk).2.le)

theorem band [BaseAPI] [ReflectionAPI] (hp : 1 ≤ p) : ThinCut p (cut p) :=
  thin (zero_lt_one.trans_le hp)
    (laws (fun _ _ => abs_diff_low ..) (fun _ _ => rfl)) (fun h => h)

theorem bandT [BaseAPI] [ReflectionAPI] (hp : 1 ≤ p) : ThinCut p (cutT p) := by
  unfold cutT
  refine thin (zero_lt_one.trans_le hp) (laws ?_ ?_) (fun he => left_ne_zero_of_mul he)
  · intro l t
    rw [abs_mul]
    exact (mul_le_of_le_one_left (abs_nonneg _) (abs_diff_low ..)).trans (hi_norm _)
  · intro l t
    rw [mul_neg, neg_div, low_neg]

theorem timeT (hp : 1 ≤ p) (h : (cutT p).get j i ≠ 0) :
    p / 64 ≤ |tau i.1.1| := by
  obtain ⟨k, hi, -, hk⟩ := support h
  rw [hi.time]
  by_contra! hs
  refine right_ne_zero_of_mul hk (sub_eq_zero.mpr (lo_one ?_).symm)
  have hp' := zero_lt_one.trans_le hp
  rw [abs_div, abs_mul, abs_of_pos (by norm_num : (0 : ℝ) < 64),
    abs_of_pos hp', div_le_iff₀ hp']
  linarith only [hs]

theorem eqT (hp : 1 ≤ p) (h : p / 32 ≤ |tau i.1.1|) :
    (cutT p).get j i = (cut p).get j i := by
  refine agree (fun k hi _ => ?_)
  rw [lo_zero, sub_zero, mul_one]
  have hp' := zero_lt_one.trans_le hp
  rw [← hi.time, abs_div, abs_mul, abs_of_pos (by norm_num : (0 : ℝ) < 64),
    abs_of_pos hp', le_div_iff₀ hp']
  linarith only [h]

theorem wide [BaseAPI] [ReflectionAPI] (hp : 1 ≤ p) : WideCut p (vent p) := by
  have hp' := zero_lt_one.trans_le hp
  have h : CutLaws (vent p) :=
    laws (fun _ _ => abs_diff_low ..) (fun _ _ => rfl)
  have hs {j i} (he : (vent p).get j i ≠ 0) :
      lam i.1 ∈ Set.Icc (p / 2 ^ 35) (2 ^ 35 * p) := by
    obtain ⟨k, hi, -, hk⟩ := support he
    have hg := vent_support hp' hk
    rw [abs_of_pos (lam_pos _)] at hg
    constructor
    · linarith only [hp, hg.1, hi.symm.ratio]
    · linarith only [hp, hg.2, hi.ratio]
  exact ⟨h, fun he => (hs he).1, fun he => (hs he).2,
    rect h (fun he => (hs he).2)⟩

theorem wide_eq (hp : 1 ≤ p)
    (h : lam i.1 ∈ Set.Icc (p / 2 ^ 24) (2 ^ 24 * p) ∨
      lam j.1 ∈ Set.Icc (p / 2 ^ 24) (2 ^ 24 * p)) :
    (vent p).get j i = unit i j := by
  have hp' := zero_lt_one.trans_le hp
  refine plateau fun k hi hj => vent_one ?_
  suffices ∀ a, Touch a k → lam a.1 ∈ Set.Icc (p / 2 ^ 24) (2 ^ 24 * p) →
      lam k.1 / p ∈ Set.Icc (1 / 2 ^ 30) (2 ^ 30) from h.elim (this i hi) (this j hj)
  rintro a ha ⟨hl, hu⟩
  constructor
  · rw [le_div_iff₀ hp']
    linarith only [hp, hl, ha.ratio]
  · rw [div_le_iff₀ hp']
    linarith only [hp, hu, ha.symm.ratio]

end

theorem top [Request] [Design] [Moment] [BaseAPI] [MirrorOK] [ReflectionAPI]
    {p} (hp : 1 ≤ p) : HighCut p (cutTop p) := by
  unfold cutTop
  split
  · refine high (laws (fun _ _ => hi_norm _) (fun _ _ => rfl)) ?_
    intro l t hl he
    by_contra! h
    refine he (sub_eq_zero.mpr (lo_one ?_).symm)
    have hp' := zero_lt_one.trans_le hp
    rw [abs_of_pos (by positivity), div_le_iff₀ hp']
    linarith only [h]
  · exact (band hp).toHighCut

/-! ## Partitions -/

theorem partition [Period] [MirrorOK] {A : Type} (s : Finset A) (f : A → Mask)
    (x : CField Ix.State)
    (ht : ∀ i, x i ≠ 0 → ∀ k : Idx, Touch i k →
      ∑ a ∈ s, f a (lam k.1) (tau k.1.1) = 1) :
    ∑ a ∈ s, cutOp (f a) x = x := by
  have key (y : CField Ix.State)
      (h : ∀ k, y k ≠ 0 → ∃ i, x i ≠ 0 ∧ Touch i k) :
      ∑ a ∈ s, plain (f a) y = y := by
    funext k
    rw [Finset.sum_apply]
    simp_rw [plain_ap]
    rw [← Finset.sum_mul, ← Complex.ofReal_sum]
    by_cases e : y k = 0
    · rw [e, mul_zero]
    obtain ⟨i, hi, g⟩ := h k e
    rw [ht i hi k g, Complex.ofReal_one, one_mul]
  simp_rw [cut_ap]
  rw [← Finset.smul_sum, Finset.sum_add_distrib,
    key x (fun k e => ⟨k, e, .refl _⟩), ← map_sum, key (W x),
    MirrorOK.state.inv, ← two_smul ℂ, inv_smul_smul₀ (by norm_num)]
  intro k hk
  obtain ⟨i, he, hi⟩ := exists_of_ap_ne hk
  exact ⟨i, hi, (wall_touch he).symm⟩

theorem partition_top [Request] [Design] [Moment] [MirrorOK] :
    ∑ p ∈ allBands, cutTop p = 1 := by
  let f (p : ℝ) : Mask := if p = overflow
    then fun l _ => 1 - bumpLow (2 * l / p)
    else fun l _ => bumpBand (l / p)
  have he (p) : cutTop p = cutOp (f p) := by
    unfold cutTop f
    split <;> rfl
  simp_rw [he]
  refine MatOp.ext fun j i => ?_
  rw [MatOp.one_get]
  change (∑ p ∈ allBands, cutOp (f p)).col i j = unit i j
  rw [← MatOp.ap_unit, MatOp.sum_ap, partition]
  intro _ _ k _
  rw [allBands, Finset.sum_insert dy_ov, show f overflow = _ from ite_eq_left rfl]
  dsimp only
  rw [← dy_sum (one_le_lam k.1)]
  have hd : ∑ p ∈ dyads, f p (lam k.1) (tau k.1.1) =
      ∑ p ∈ dyads, bumpBand (lam k.1 / p) := by
    refine Finset.sum_congr rfl fun p hp => ?_
    rw [show f p = _ from ite_eq_right (by rintro rfl; exact dy_ov hp)]
  rw [hd, sub_add_cancel]

theorem partition_tray [Period] [MirrorOK] {p : ℝ} (hp : 1 ≤ p)
    {x : CField Ix.State} (hx : traySupport p x) :
    ∑ j, cut (tray p j) x = x := by
  unfold cut
  refine partition _ _ _ (fun i hi k ht => ?_)
  let u := max 1 (p / 2 ^ 40)
  let r := lam k.1 / u
  obtain ⟨hl, hu⟩ := hx i hi
  have hu₁ : p / 2 ^ 40 ≤ u := le_max_right ..
  have hu₀ : 0 < u := zero_lt_one.trans_le (le_max_left ..)
  have hlo : 1 ≤ r := (one_le_div hu₀).mpr (max_le (one_le_lam _)
    (by linarith only [hp, hl, ht.ratio]))
  have hhi : r ≤ 2 ^ 80 := (div_le_iff₀ hu₀).mpr
    (by linarith only [hu₁, hp, hu, ht.symm.ratio])
  simp only [tray, ← div_div]
  rw [Fin.sum_univ_eq_sum_range (fun i => bumpBand (r / 2 ^ i)), telescoping,
    lo_one, lo_zero, sub_zero]
  · exact le_abs.mpr (.inl (by linarith only [hlo]))
  · rw [abs_le]; constructor <;> linarith only [hlo, hhi]

public theorem provideCut [BaseAPI] [MirrorOK] [ReflectionAPI] : CutAPI where
  cut_laws := band
  cutT_laws := bandT
  cutT_time hp := timeT hp
  cutT_eq hp := eqT hp
  vent_laws := wide
  vent_eq hp := wide_eq hp
  top_laws := top
  cutTop_sum := partition_top
  overflow_not_mem := dy_ov
  one_mem := dy_one
  overflow_size := ov_size
  dyads_size := dy_size
  allBands_size := all_size
  cutTop_eq := top_eq
  bumpBand_sum := dy_sum
  bumpLow_eq_one := lo_one
  bumpLow_eq_zero := lo_zero
  bumpLow_mem := lo_mem
  bumpBand_mem := band_mem
  bumpBand_support := band_support
  bumpLow_smooth := lo_smooth
  bumpBand_smooth := band_smooth
  ventProfile_one := vent_one
  tray_sum hp := partition_tray hp

scoped[OAI.MathematicalPhysics.VacuumCollapse.SmoothBranching.Assembly.Main] attribute [instance] SmoothBranching.ADS.Null.Cutting.provideCut

end

end OAI.MathematicalPhysics.VacuumCollapse.SmoothBranching.ADS.Null.Cutting
