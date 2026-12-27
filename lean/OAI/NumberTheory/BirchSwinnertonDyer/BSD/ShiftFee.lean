module
public import OAI.NumberTheory.BirchSwinnertonDyer.BSD.RibbonPrice
public import OAI.NumberTheory.BirchSwinnertonDyer.BSD.P4.Wide.Fee


@[expose] public noncomputable section

namespace OAI.NumberTheory.BirchSwinnertonDyer.BSD

open Real P4

namespace P4.Spoke

variable (w : Spoke) (v : Place ℚ)

/-- Additive overhead in root units. -/
def overhead : ℝ := max (w.price v 0) (exp w.lo * w.revPrice v 0)

lemma overhead_nonneg : 0 ≤ w.overhead v :=
  le_max_of_le_left (w.price_nonneg v le_rfl)

lemma price_le (x : ℝ) : w.price v x ≤ exp w.hi * x + w.overhead v := by
  have : w.price v x = exp w.hi * x + w.price v 0 := by
    unfold price P2.Seam.price; ring
  rw [this]; exact add_le_add le_rfl (le_max_left ..)

lemma revPrice_le (x : ℝ) : exp w.lo * w.revPrice v x ≤ x + w.overhead v := by
  have : w.revPrice v x = exp (-w.lo) * x + w.revPrice v 0 := by
    unfold revPrice P2.Seam.price; ring
  rw [this, mul_add, ← mul_assoc, ← exp_add, add_neg_cancel, exp_zero, one_mul]
  exact add_le_add le_rfl (le_max_right ..)

/-- Output pole paying for the given pole `x`. -/
def shiftPole (x : ℝ) : ℝ :=
  if 0 < x then exp w.hi * x + w.overhead v
  else min 0 (exp w.lo * x + w.overhead v)

@[simp] lemma shiftPole_zero : w.shiftPole v 0 = 0 := by
  simp [shiftPole,w.overhead_nonneg v]

lemma shiftPole_mono : Monotone (w.shiftPole v) := by
  intro x y h
  unfold shiftPole
  split
  · next hx => rw [_root_.ite_eq_left (hx.trans_le h)]; gcongr
  split
  · apply min_le_of_left_le
    exact add_nonneg (by positivity) (w.overhead_nonneg v)
  gcongr

lemma low_shiftPole (y) :
    w.shiftPole v (min 0 (exp (-w.lo) * (y - w.overhead v))) ≤ y := by
  rw [shiftPole, _root_.ite_eq_right (not_lt.mpr (min_le_left ..))]
  apply min_le_of_right_le
  refine add_le_of_le_sub_right ?_
  refine (mul_le_mul_of_nonneg_left (min_le_right ..) (exp_pos _).le).trans ?_
  rw [← mul_assoc, ← exp_add, add_neg_cancel, exp_zero, one_mul]

lemma high_shiftPole (y) :
    y ≤ w.shiftPole v (max 0 (exp (-w.hi) * y)) := by
  rcases le_or_gt y 0 with h|h
  · exact h.trans (by simpa using w.shiftPole_mono v (le_max_left 0 (exp (-w.hi) * y)))
  have hp := mul_pos (exp_pos (-w.hi)) h
  rw [max_eq_right hp.le, shiftPole, _root_.ite_eq_left hp, ← mul_assoc, ← exp_add, add_neg_cancel,
    exp_zero, one_mul]
  exact le_add_of_nonneg_right (w.overhead_nonneg v)

/-- Shift fee for changing root across a spoke. Zero cost at pole zero.
`exp w.hi * x + w.overhead v` for positive `x`. For negative `x`,
`exp w.lo * x + w.overhead v`, capped at zero. -/
def shiftFee : Wide.Fee (Place ℚ) where
  get v := ⟨w.shiftPole v, w.shiftPole_mono v,
    fun y => ⟨_,w.low_shiftPole v y⟩, fun y => ⟨_,w.high_shiftPole v y⟩⟩
  finite := by simp [Function.HasFiniteSupport]

lemma shiftFee_apply (x) :
    w.shiftFee v x =
      if 0 < x then exp w.hi * x + w.overhead v
      else min 0 (exp w.lo * x + w.overhead v) := rfl

@[simp] lemma shiftFee_at_zero : w.shiftFee v 0 = 0 := w.shiftPole_zero v

@[simp] lemma shiftFee_pay_zero : w.shiftFee.pay 0 = 0 := by ext; simp

lemma shiftFee_nonneg {x} (h : 0 ≤ x) : 0 ≤ w.shiftFee v x := by
  simpa using (w.shiftFee v).mono h

lemma shiftFee_pos {x} (h : 0 < x) : 0 < w.shiftFee v x := by
  rw [shiftFee_apply, _root_.ite_eq_left h]
  exact add_pos_of_pos_of_nonneg (by positivity) (w.overhead_nonneg v)

lemma shiftFee_nonpos {x} (h : x ≤ 0) : w.shiftFee v x ≤ 0 := by
  simpa using (w.shiftFee v).mono h

lemma price_le_shiftFee {x} (h : 0 < x) : w.price v x ≤ w.shiftFee v x := by
  rw [shiftFee_apply, _root_.ite_eq_left h]
  exact w.price_le ..

lemma shiftFee_rev {x y} (hy : y < 0) (h : w.shiftFee v x ≤ y) :
    w.revPrice v (-y) ≤ -x := by
  have hx : x < 0 := lt_of_not_ge fun n => hy.not_ge ((w.shiftFee_nonneg v n).trans h)
  rw [shiftFee_apply, _root_.ite_eq_right hx.not_gt, min_le_iff] at h
  replace h := h.resolve_left hy.not_ge
  apply le_of_mul_le_mul_left _ (exp_pos w.lo)
  exact (w.revPrice_le ..).trans (by linarith)

lemma shiftFee_le (x) :
    w.shiftFee v x ≤ max (exp w.lo * x) (exp w.hi * x) + w.overhead v := by
  rw [shiftFee_apply]
  split
  · gcongr; exact le_max_right ..
  · apply min_le_of_right_le
    gcongr
    exact le_max_left ..

lemma shiftFee_nonneg_le {x} (hx : 0 ≤ x) :
    w.shiftFee v x ≤ exp w.hi * x + w.overhead v := by
  rcases hx.eq_or_lt with e|p
  · simpa [← e] using w.overhead_nonneg v
  rw [shiftFee_apply, _root_.ite_eq_left p]

lemma shiftFee_nonpos_le {x} (hx : x ≤ 0) :
    w.shiftFee v x ≤ exp w.lo * x + w.overhead v := by
  rw [shiftFee_apply, _root_.ite_eq_right hx.not_gt]; exact min_le_right ..

lemma le_shiftFee_nonneg {x} (hx : 0 ≤ x) :
    exp w.hi * x ≤ w.shiftFee v x := by
  rcases hx.eq_or_lt with e|p
  · simp [← e]
  rw [shiftFee_apply, _root_.ite_eq_left p]
  exact le_add_of_nonneg_right (w.overhead_nonneg v)

lemma le_shiftFee_nonpos {x} (hx : x ≤ 0) :
    exp w.lo * x ≤ w.shiftFee v x := by
  rw [shiftFee_apply, _root_.ite_eq_right hx.not_gt]
  exact le_min (mul_nonpos_of_nonneg_of_nonpos (exp_pos _).le hx)
    (le_add_of_nonneg_right (w.overhead_nonneg v))

lemma Valid.le_shiftFee {w} (h : Valid w) (x) :
    max (exp w.lo * x) (exp w.hi * x) ≤ w.shiftFee v x := by
  have hle := exp_le_exp.mpr h.lo_le_hi
  rcases le_total 0 x with p|p
  · rw [max_eq_right (mul_le_mul_of_nonneg_right hle p)]
    exact le_shiftFee_nonneg w v p
  · rw [max_eq_left (mul_le_mul_of_nonpos_right hle p)]
    exact le_shiftFee_nonpos w v p


namespace Zoom

variable {z : ℝ} {w w' : Spoke}

lemma overhead (h : Zoom z w w') : w'.overhead v = z * w.overhead v := by
  have e := h.price v 0
  have f := h.revPrice v 0
  rw [mul_zero] at e f
  unfold Spoke.overhead
  rw [h.lo,e,f,mul_left_comm (exp _) z, mul_max_of_nonneg _ _ h.pos.le]

lemma shiftFee (h : Zoom z w w') (x) :
    w'.shiftFee v (z*x) = z * w.shiftFee v x := by
  simp only [shiftFee_apply,mul_pos_iff_of_pos_left h.pos,h.hi,h.lo,h.overhead]
  split
  · ring
  · rw [mul_min_of_nonneg _ _ h.pos.le,mul_zero]
    congr 1
    ring

lemma shiftFee_pay (h : Zoom z w w') (a) :
    w'.shiftFee.pay (z • a) = z • w.shiftFee.pay a := by
  ext i; exact h.shiftFee i _

end Zoom

@[simp] lemma overhead_zero : overhead 0 v = 0 := by
  have h : Zoom 2 0 0 := ⟨by norm_num, by simp⟩
  linarith [h.overhead v]

@[simp] lemma shiftFee_zero : shiftFee 0 = 1 := by
  ext v x
  simp only [shiftFee_apply, hi_zero,lo_zero,exp_zero,one_mul,overhead_zero,add_zero,
    Wide.Fee.one_apply, Wide.Toll.one_apply]
  split
  · rfl
  · exact min_eq_right (not_lt.mp ‹_›)

end P4.Spoke

namespace P3.Stars.Aster
open P2

variable {ι : Type}

open Classical in
/-- Spoke joining roots (of the SECOND star). Zero in same-root case. -/
def connector (A B : Aster ι GQ) : Spoke :=
  if A.root = B.root then 0 else B.spoke A.root

abbrev shiftFee (A B : Aster ι GQ) : Wide.Fee (Place ℚ) :=
  (A.connector B).shiftFee

variable {A B : Aster ι GQ}

lemma connector_same (e : A.root = B.root) : A.connector B = 0 := by
  simp [connector,e]

lemma connector_move (ne : A.root ≠ B.root) : A.connector B = B.spoke A.root := by
  simp [connector,ne]

@[simp] lemma connector_self (A : Aster ι GQ) : A.connector A = 0 := connector_same rfl

lemma Arithmetic.connector (h : B.Arithmetic) (hab : A ≤ B) : (A.connector B).Valid := by
  by_cases e : A.root = B.root
  · simp [connector_same e]
  rw [connector_move e]
  exact h _ ⟨hab.1 A.root_mem,e⟩

lemma shiftFee_same (e : A.root = B.root) : A.shiftFee B = 1 := by
  simp [shiftFee,connector_same e]

lemma shiftFee_move (ne : A.root ≠ B.root) :
    A.shiftFee B = (B.spoke A.root).shiftFee := by
  rw [shiftFee,connector_move ne]

end P3.Stars.Aster

end OAI.NumberTheory.BirchSwinnertonDyer.BSD
