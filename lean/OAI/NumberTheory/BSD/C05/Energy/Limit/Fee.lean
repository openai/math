module
public import OAI.NumberTheory.BSD.Prob.Degree.Basic

@[expose] public noncomputable section

namespace OAI.NumberTheory.BSD.Degree
open HeckeWeil.AR

variable {L ι : Type*} [RankLat L] [Fintype ι]

section raw
variable (V : ι → L) (a : ι → ℝ)

/-- Total charge at a cut x. -/
def receipt (x : L) : ℝ := ∑ i, max (a i) 0 * len (x ⊓ V i)

/-- Sum of the weights, replacing negative weights by zero as in `receipt`. -/
def volumeFee : ℝ := ∑ i, max (a i) 0

lemma volumeFee_nonneg : 0 ≤ volumeFee a := Finset.sum_nonneg fun _ _ => le_max_right ..

lemma volumeFee_eq {a : ι → ℝ} (ha : 0 ≤ a) : volumeFee a = ∑ i, a i :=
  Finset.sum_congr rfl fun i _ => max_eq_left (ha i)

lemma receipt_eq {a : ι → ℝ} (ha : 0 ≤ a) (x : L) :
    receipt V a x = ∑ i, a i * len (x ⊓ V i) :=
  Finset.sum_congr rfl fun i _ => by rw [max_eq_left (show 0 ≤ a i from ha i)]

lemma receipt_diff_le (x y : L) :
    receipt V a x - receipt V a y ≤ volumeFee a * gap x y := by
  rw [receipt, receipt, volumeFee, Finset.sum_mul, ← Finset.sum_sub_distrib]
  refine Finset.sum_le_sum fun i _ => ?_
  rw [← mul_sub]
  exact mul_le_mul_of_nonneg_left
    ((sub_le_gap ..).trans (gap_inf_right_le ..)) (le_max_right ..)

lemma receipt_monotone : Monotone (receipt V a) := by
  intro x y h
  simpa [gap_of_le h] using receipt_diff_le V a x y

lemma receipt_bot : receipt V a ⊥ = 0 := by simp [receipt]

lemma receipt_nonneg (x : L) : 0 ≤ receipt V a x :=
  receipt_bot V a ▸ receipt_monotone V a (bot_le (a := x))

lemma receipt_le (x : L) : receipt V a x ≤ volumeFee a * len x := by
  simpa [receipt_bot, gap_eq] using receipt_diff_le V a x ⊥

lemma receipt_supermod (x y : L) :
    receipt V a x + receipt V a y ≤ receipt V a (x ⊓ y) + receipt V a (x ⊔ y) := by
  simp only [receipt, ← Finset.sum_add_distrib]
  refine Finset.sum_le_sum fun i _ => ?_
  simp only [← mul_add]
  apply mul_le_mul_of_nonneg_left _ (le_max_right ..)
  rw [← len_val]
  refine add_le_add (len_mono ?_) (len_mono ?_)
  · exact le_inf (le_inf (inf_le_left.trans inf_le_left)
      (inf_le_right.trans inf_le_left)) (inf_le_left.trans inf_le_right)
  · exact sup_le (inf_le_inf_right _ le_sup_left) (inf_le_inf_right _ le_sup_right)

lemma continuous_receipt : Continuous (receipt V a) :=
  continuous_finsetSum _ fun _ _ =>
    continuous_const.mul (continuous_id'.inf continuous_const).len

end raw

variable (D : Degree L)

/-- The degree with charges a at cuts V. Use d_fee on regular inputs. -/
def fee (V : ι → L) (a : ι → ℝ) : Degree L :=
  D.addRegular _ (receipt_bot V a) (receipt_supermod V a)
    ⟨_, fun x => receipt_monotone V a (le_top (a := x))⟩

variable (V : ι → L) (a : ι → ℝ) {x : L}

@[simp] lemma reg_fee : (D.fee V a).reg = D.reg := rfl

lemma d_fee_eq (hx : D.reg x) : (D.fee V a).d x = D.d x + receipt V a x :=
  D.d_addRegular hx

lemma d_fee {a : ι → ℝ} (ha : 0 ≤ a) (hx : D.reg x) :
    (D.fee V a).d x = D.d x + ∑ i, a i * len (x ⊓ V i) := by
  rw [D.d_fee_eq _ _ hx, receipt_eq V ha]

lemma Closed.fee {D : Degree L} (h : D.Closed) (V : ι → L) (a : ι → ℝ) :
    (D.fee V a).Closed :=
  h.addRegular (continuous_receipt V a)

@[simp] lemma fee_zero : D.fee V 0 = D := by
  ext x hx
  · rfl
  rw [D.d_fee V le_rfl hx]; simp

/-! ## Translating strikes -/

section
variable {p q : L}

lemma le_callBetween_fee (hp : D.reg p) (hpq : p ≤ q) (s : ℝ) :
    D.callBetween p q s ≤ (D.fee V a).callBetween p q s := by
  apply D.callBetween_le hp hpq
  intro x hx hpx hxq
  apply le_trans _ ((D.fee V a).le_callBetween hx hpx hxq _)
  rw [D.d_fee_eq _ _ hx, D.d_fee_eq _ _ hp]
  linarith only [receipt_monotone V a hpx]

lemma callBetween_fee_le (hp : D.reg p) (hpq : p ≤ q) (s : ℝ) :
    (D.fee V a).callBetween p q s ≤ D.callBetween p q (s - volumeFee a) := by
  apply (D.fee V a).callBetween_le hp hpq
  intro x hx hpx hxq
  apply le_trans _ (D.le_callBetween hx hpx hxq _)
  rw [D.d_fee_eq _ _ hx, D.d_fee_eq _ _ hp]
  have h := receipt_diff_le V a x p
  rw [gap_of_ge hpx] at h
  linarith only [h]

lemma putBetween_fee_le (hp : D.reg p) (hq : D.reg q) (hpq : p ≤ q) (s : ℝ) :
    (D.fee V a).putBetween p q s ≤ D.putBetween p q s := by
  rw [putBetween, putBetween, add_le_add_iff_right, sub_le_iff_le_add]
  apply (D.fee V a).callBetween_le hp hpq
  intro x hx hpx hxq
  rw [D.d_fee_eq _ _ hx, D.d_fee_eq _ _ hp, D.d_fee_eq _ _ hq]
  linarith only [receipt_monotone V a hxq, D.le_callBetween hx hpx hxq s]

lemma le_putBetween_fee (hp : D.reg p) (hq : D.reg q) (hpq : p ≤ q) (s : ℝ) :
    D.putBetween p q (s - volumeFee a) ≤ (D.fee V a).putBetween p q s := by
  rw [putBetween, putBetween, ← le_sub_iff_add_le, sub_le_iff_le_add]
  apply D.callBetween_le hp hpq
  intro x hx hpx hxq
  have hc := (D.fee V a).le_callBetween hx hpx hxq s
  rw [D.d_fee_eq _ _ hx, D.d_fee_eq _ _ hp] at hc
  rw [D.d_fee_eq _ _ hp, D.d_fee_eq _ _ hq]
  have h := receipt_diff_le V a q x
  rw [gap_of_ge hxq] at h
  linarith only [h,hc]

end

lemma le_call_fee (s : ℝ) : D.call s ≤ (D.fee V a).call s :=
  D.le_callBetween_fee V a D.reg_bot bot_le s

lemma call_fee_le (s : ℝ) :
    (D.fee V a).call s ≤ D.call (s - volumeFee a) :=
  D.callBetween_fee_le V a D.reg_bot bot_le s

lemma put_fee_le (s : ℝ) : (D.fee V a).put s ≤ D.put s :=
  D.putBetween_fee_le V a D.reg_bot D.reg_top bot_le s

lemma le_put_fee (s : ℝ) :
    D.put (s - volumeFee a) ≤ (D.fee V a).put s :=
  D.le_putBetween_fee V a D.reg_bot D.reg_top bot_le s

/-! ## Charge by one cut -/

/-- Add one indicator charge. -/
def feeOne (y : L) : Degree L := D.fee (fun _ : Unit => y) (fun _ => 1)

@[simp] lemma reg_feeOne (y : L) : (D.feeOne y).reg = D.reg := rfl

lemma d_feeOne (y : L) (hx : D.reg x) :
    (D.feeOne y).d x = D.d x + len (x ⊓ y) := by
  rw [feeOne, D.d_fee _ (fun _ => zero_le_one) hx]
  simp

@[simp] lemma feeOne_bot : D.feeOne ⊥ = D := by
  ext x hx
  · rfl
  rw [D.d_feeOne _ hx]; simp

lemma Closed.feeOne {D : Degree L} (h : D.Closed) (y : L) : (D.feeOne y).Closed :=
  h.fee _ _

lemma call_feeOne_le (y : L) (s : ℝ) :
    (D.feeOne y).call s ≤ D.call (s - 1) := by
  refine (D.call_fee_le ..).trans ?_
  simp [volumeFee]

lemma put_feeOne_le (y : L) (s : ℝ) :
    (D.feeOne y).put s ≤ D.put s :=
  D.put_fee_le _ _ s

end OAI.NumberTheory.BSD.Degree
