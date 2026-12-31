module

public import OAI.NumberTheory.Langlands.ArithmeticIntersections.Literal.Panel.Echo
public import OAI.NumberTheory.Langlands.ArithmeticIntersections.Literal.Panel.Intrinsic

/-!
# Power-basis principal fractions from the Cauchy kernel
-/

@[expose] public section

noncomputable section

namespace OAI.NumberTheory.Langlands.ArithmeticIntersections.Literal.Panel

open Study Polynomial

variable {p : ℕ} [Fact p.Prime]
local notation "K" => Cp p
variable {P : Panel p}

namespace Parts

open Pin

variable {b : Pin p} {x t : Pt P} {n : ℕ}

lemma center_pure {i : ℕ} (hi : i < n) : PureNum x n (b.center x n i) := by
  let g (k r : ℕ) (y : Pt P) :=
    ((P.F.coeff k).eval y.z * y.u^(k-1-r)) / diffU y y
  have hnum (y w : Pt P) :
      numerator y w = ∑ k ∈ Finset.range (P.F.natDegree+1),
        ∑ r ∈ Finset.range k, g k r y * w.u^r := by
    rw [numerator]
    conv_lhs => enter [1]; rw [diffU]
    simp only [gs,Finset.mul_sum,Finset.sum_div,g]
    congr 1
    ext k
    congr 1
    ext r
    ring
  have hg (k r : ℕ) : b.On x (g k r) :=
    (diskArena K).div ((on_z.poly _).mul (on_u.pow _)) ((b.reg_ball x).diffU (b.reg_ball x))
      (by norm_num) (fun _ => le_diffU _)
  have hcoef (w : Pt P) (j : ℕ) :
      b.coef x (fun y => numerator y w) j =
        ∑ k ∈ Finset.range (P.F.natDegree+1), ∑ r ∈ Finset.range k, b.coef x (g k r) j * w.u^r := by
    simp_rw [hnum]
    rw [coef_sum (fun k _ => on_sum (fun r _ => (hg k r).mul (on_const _)))]
    simp_rw [coef_sum (fun r _ => (hg _ r).mul (on_const _)),coef_mul_const (hg ..)]
  unfold Pin.center
  simp only [hcoef,Finset.sum_mul]
  apply PureNum.sum
  intro j hj
  apply PureNum.sum
  intro k hk
  apply PureNum.sum
  intro r hr
  simp only [Finset.mem_range] at hj hk hr
  simpa only [pow_add,mul_assoc] using PureNum.term (x:=x)
    (by omega : j+(n-1-i)<n) (by omega : r < P.F.natDegree) (b.coef x (g k r) j)

private lemma ok (b : Pin p) (P : Panel p) : b.FieldOK P ⊤ := by
  constructor
  · exact ⟨by simp,by simp⟩
  · simp

/-- Numerator for the k-th principal-fraction moment (local coordinates). -/
def num (b : Pin p) (x : Pt P) (n k : ℕ) (w : Pt P) : K :=
  ∑ i ∈ Finset.range n, b.center x n i w * shiftCoeff (0-x.z) i k

def localFraction (b : Pin p) (x : Pt P) (n k : ℕ) (w : Pt P) : K :=
  b.jet x 0 n (fun y => cauchy y w) k

lemma num_pure (k : ℕ) : PureNum x n (num b x n k) :=
  PureNum.sum (fun _ hi => (center_pure (Finset.mem_range.mp hi)).mul_const _)

lemma fraction_on (h : ‖b.a‖ < dist x t) (n k : ℕ) :
    b.On t (localFraction b x n k) :=
  (((pair_cauchy (ok b P).toBaseField h).bi le_rfl).swap.small_jet (by simp) n k).reg

lemma fraction_mul (h : ‖b.a‖ < dist x t) (n k : ℕ) :
    localFraction b x n k t * (t.z-x.z)^n = num b x n k t := by
  have hg := (pair_cauchy (ok b P).toBaseField h).swap.small (x:=t) (y:=x)
    (by rw [dist_comm t])
  rw [localFraction, ← jet_mul_const hg.reg,b.jet_shift 0 x.z]
  unfold num
  apply Finset.sum_congr rfl
  intro i hi
  rw [center_far (ok b P).toBaseField h le_rfl (Finset.mem_range.mp hi)]
  rfl

lemma fraction_disk (h : ‖b.a‖ < dist x t) (n k : ℕ) (w : Pt P) (hw : dist w t ≤ ‖b.a‖) :
    localFraction b x n k w * (w.z-x.z)^n = num b x n k w :=
  fraction_mul (h.trans_le (guard_far h x (show dist x t ≤ dist x t from le_rfl) hw)) n k

lemma num_source {j : ℕ} (hj : j < n) (k : ℕ) :
    b.coef x (num b x n k) (n-1-j) = shiftCoeff (0-x.z) j k := by
  have h (i : ℕ) (hi : i ∈ Finset.range n) :
      b.coef x (fun w => b.center x n i w * shiftCoeff (0-x.z) i k) (n-1-j) =
        if i = j then shiftCoeff (0-x.z) i k else 0 := by
    replace hi := Finset.mem_range.mp hi
    have hj' : n-1-j < n := by omega
    rw [coef_mul_const ((center_pure hi).on_disk ..), ← b.jet_center hj',
      jet_center_source (ok b P) (by simp [Over]) hi hj']
    split_ifs <;> first | omega | simp
  unfold num
  rw [coef_sum (fun i hi => ((center_pure (Finset.mem_range.mp hi)).on_disk ..).mul (on_const _)),
    Finset.sum_congr rfl h]
  simp [hj]

lemma num_other (ht : t ≠ x) (hz : t.z = x.z) {j : ℕ} (hj : j < n) (k : ℕ) :
    b.coef t (num b x n k) j = 0 := by
  have h : ‖b.a‖ < dist x t := by
    by_contra! hc
    have hv := dist_small (hc.trans b.le)
    rw [hz,dist_self] at hv
    exact ht (dist_eq_zero.mp hv).symm
  rw [← coef_congr (fraction_disk h n k), ← hz, coef_tpow (fraction_on h ..), ite_eq_right (not_le.mpr hj)]

/-- Numerator of a pure-negative-power section whose only prescribed nonzero
principal part is on one sheet. Denominator `(z-x.z)^n`. First n coefficients
of that **principal part alone** at infinity prescribed (unit vector) in
coordinate `Z=α z`: formula is just the binomial expansion.
-/
structure PoleNumerator (α : K) (x : Pt P) (n k : ℕ) (f : Pt P → K) : Prop where
  pureNum : PureNum x n f
  other (b : Pin p) (y : Pt P) : y ≠ x → y.z = x.z → ∀ i, i < n → b.coef y f i = 0
  source (b : Pin p) (j : ℕ) : j < n →
    α^(j+1) * ∑ i ∈ Finset.range n,
      b.coef x f (n-1-i) * shiftCoeff x.z j i =
        if k = j then 1 else 0

lemma pole_num {α : K} (ha : α ≠ 0) (k : ℕ) :
    PoleNumerator α x n k (fun w => num b x n k w * α⁻¹^(k+1)) := by
  have hf : PureNum x n (num b x n k) := num_pure k
  refine ⟨hf.mul_const _,fun c y hy hz i hi => ?_,fun c j hj => ?_⟩
  · rw [coef_mul_const (hf.on_disk ..),coef_intrinsic (hf.on_disk c y) (hf.on_disk b y),
      num_other hy hz hi, zero_mul]
  · have H (i : ℕ) (hi : i ∈ Finset.range n) :
        c.coef x (fun w => num b x n k w * α⁻¹^(k+1)) (n-1-i) * shiftCoeff x.z j i =
          shiftCoeff x.z j i * shiftCoeff (0-x.z) i k * α⁻¹^(k+1) := by
      rw [coef_mul_const (hf.on_disk ..),coef_intrinsic (hf.on_disk c x) (hf.on_disk b x),
        num_source (Finset.mem_range.mp hi)]
      ring
    rw [Finset.sum_congr rfl H,← Finset.sum_mul,← shiftCoeff_add _ _ hj,
      add_sub_cancel _ _, shiftCoeff_zero]
    split
    · subst j
      rw [one_mul,← mul_pow,mul_inv_cancel₀ ha,one_pow]
    · simp

private lemma unipotent (a : K) (f g : ℕ → K)
    (h : ∀ j, j < n → ∑ i ∈ Finset.range n, f i * shiftCoeff a j i =
      ∑ i ∈ Finset.range n, g i * shiftCoeff a j i) :
    ∀ j, j < n → f j = g j := by
  intro j hj
  induction j using Nat.strong_induction_on with
  | h j ih =>
    have H := sub_eq_zero.mpr (h j hj)
    rw [← Finset.sum_sub_distrib,Finset.sum_eq_single_of_mem j (Finset.mem_range.mpr hj)] at H
    · simpa [shiftCoeff,sub_eq_zero] using H
    · intro i _ hij
      rcases hij.lt_or_gt with hij|hij
      · rw [ih _ hij (hij.trans hj),sub_self]
      · rw [shiftCoeff_eq_zero _ hij,mul_zero,mul_zero,sub_self]

theorem PoleNumerator.unique {f g : Pt P → K} {α : K} {k : ℕ}
    (hf : PoleNumerator α x n k f) (hg : PoleNumerator α x n k g)
    (ha : α ≠ 0) (hx : FullFiber x) : f = g := by
  obtain ⟨b,_⟩ := pin_small p zero_lt_one
  apply hf.pureNum.unique hg.pureNum hx b
  intro y hy i hi
  by_cases he : y = x
  · subst y
    have h := unipotent (n:=n) x.z (fun j => b.coef x f (n-1-j))
      (fun j => b.coef x g (n-1-j))
      (fun j hj => mul_left_cancel₀ (pow_ne_zero (j+1) ha) ((hf.source b j hj).trans
        (hg.source b j hj).symm)) (n-1-i) (by omega)
    simpa only [show n-1-(n-1-i)=i by omega] using h
  · rw [hf.other b y he hy i hi,hg.other b y he hy i hi]

theorem pole_exists {α : K} (ha : α ≠ 0) (x : Pt P) (n k : ℕ) :
    ∃ f, PoleNumerator α x n k f := by
  obtain ⟨b,_⟩ := pin_small p zero_lt_one
  exact ⟨_,pole_num (b:=b) ha k⟩

end Parts

end OAI.NumberTheory.Langlands.ArithmeticIntersections.Literal.Panel
