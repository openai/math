module

public import Mathlib.Algebra.Order.Ring.Archimedean

/-!
# Growth comparisons in a non-Archimedean ordered ring

Small convenience layer over Mathlib's `ArchimedeanClass`. In particular use this with
a hyperreal field for asymptotic estimates. Note the zero conventions.
-/

@[expose] public section

namespace OAI.Analysis.Langlands

open ArchimedeanClass

section Ring

variable {K : Type*} [CommRing K] [LinearOrder K] [IsStrictOrderedRing K]
variable {x y z u v : K}

/-- `x ≼ₙ y` iff `|x| ≤ n * |y|` for some natural `n`. -/
def LeO (x y : K) : Prop := mk y ≤ mk x

/-- `x ≺ₙ y` iff `n * |x| < |y|` for every natural `n`. In particular `y ≠ 0`. -/
def LtO (x y : K) : Prop := mk y < mk x

scoped infix:50 " ≼ₙ " => LeO
scoped infix:50 " ≺ₙ " => LtO

/-- Bounded in absolute value by a natural number. -/
def Limited (x : K) : Prop := x ≼ₙ 1

/-- Smaller in absolute value than any positive rational number. -/
def Infinitesimal (x : K) : Prop := x ≺ₙ 1

/-- Positive and unlimited. -/
def Huge (x : K) : Prop := 0 < x ∧ 1 ≺ₙ x

lemma leO_iff : x ≼ₙ y ↔ ∃ n : ℕ, |x| ≤ n * |y| := by
  simp only [LeO, mk_le_mk, nsmul_eq_mul]

lemma ltO_iff : x ≺ₙ y ↔ ∀ n : ℕ, n * |x| < |y| := by
  simp only [LtO, mk_lt_mk, nsmul_eq_mul]

@[simp, refl] lemma LeO.refl (x : K) : x ≼ₙ x := le_refl _
lemma LeO.rfl : x ≼ₙ x := le_refl _
@[simp] lemma ltO_irrefl (x : K) : ¬ x ≺ₙ x := lt_irrefl _

lemma LtO.le (h : x ≺ₙ y) : x ≼ₙ y := le_of_lt h

lemma LeO.trans (h : x ≼ₙ y) (g : y ≼ₙ z) : x ≼ₙ z := le_trans g h
lemma LeO.trans_lt (h : x ≼ₙ y) (g : y ≺ₙ z) : x ≺ₙ z := lt_of_lt_of_le g h
lemma LtO.trans_le (h : x ≺ₙ y) (g : y ≼ₙ z) : x ≺ₙ z := lt_of_le_of_lt g h
lemma LtO.trans (h : x ≺ₙ y) (g : y ≺ₙ z) : x ≺ₙ z := lt_trans g h

instance : Trans (@LeO K _ _ _) LeO LeO := ⟨LeO.trans⟩
instance : Trans (@LeO K _ _ _) LtO LtO := ⟨LeO.trans_lt⟩
instance : Trans (@LtO K _ _ _) LeO LtO := ⟨LtO.trans_le⟩
instance : Trans (@LtO K _ _ _) LtO LtO := ⟨LtO.trans⟩

@[simp] lemma not_leO : ¬ x ≼ₙ y ↔ y ≺ₙ x := not_le
@[simp] lemma not_ltO : ¬ x ≺ₙ y ↔ y ≼ₙ x := not_lt

lemma leO_of_abs_le (h : |x| ≤ |y|) : x ≼ₙ y := mk_le_mk_of_abs h

lemma leO_of_le (hx : 0 ≤ x) (h : x ≤ y) : x ≼ₙ y :=
  mk_antitoneOn hx (hx.trans h) h

lemma LtO.abs_lt (h : x ≺ₙ y) : |x| < |y| :=
  lt_of_not_ge fun he => not_leO.mpr h (leO_of_abs_le he)

lemma LtO.lt (h : x ≺ₙ y) (hy : 0 ≤ y) : x < y :=
  lt_of_mk_lt_mk_of_nonneg h hy

@[simp] lemma zero_leO : 0 ≼ₙ x := le_top
@[simp] lemma leO_zero : x ≼ₙ 0 ↔ x = 0 := by simp [LeO]
@[simp] lemma zero_ltO : 0 ≺ₙ x ↔ x ≠ 0 := by rw [← not_leO, leO_zero]
@[simp] lemma not_ltO_zero : ¬ x ≺ₙ 0 := not_ltO.mpr zero_leO

lemma LtO.ne_zero (h : x ≺ₙ y) : y ≠ 0 := zero_ltO.mp (zero_leO.trans_lt h)

@[simp] lemma neg_leO : -x ≼ₙ y ↔ x ≼ₙ y := by simp [LeO]
@[simp] lemma leO_neg : x ≼ₙ -y ↔ x ≼ₙ y := by simp [LeO]
@[simp] lemma neg_ltO : -x ≺ₙ y ↔ x ≺ₙ y := by simp [LtO]
@[simp] lemma ltO_neg : x ≺ₙ -y ↔ x ≺ₙ y := by simp [LtO]

@[simp] lemma abs_leO : |x| ≼ₙ y ↔ x ≼ₙ y := by simp [LeO]
@[simp] lemma leO_abs : x ≼ₙ |y| ↔ x ≼ₙ y := by simp [LeO]
@[simp] lemma abs_ltO : |x| ≺ₙ y ↔ x ≺ₙ y := by simp [LtO]
@[simp] lemma ltO_abs : x ≺ₙ |y| ↔ x ≺ₙ y := by simp [LtO]

lemma LeO.add (h : x ≼ₙ z) (g : y ≼ₙ z) : x + y ≼ₙ z :=
  le_trans (le_min h g) (min_le_mk_add ..)
lemma LeO.sub (h : x ≼ₙ z) (g : y ≼ₙ z) : x - y ≼ₙ z :=
  le_trans (le_min h g) (min_le_mk_sub ..)
lemma LtO.add (h : x ≺ₙ z) (g : y ≺ₙ z) : x + y ≺ₙ z :=
  lt_of_lt_of_le (lt_min h g) (min_le_mk_add ..)
lemma LtO.sub (h : x ≺ₙ z) (g : y ≺ₙ z) : x - y ≺ₙ z :=
  lt_of_lt_of_le (lt_min h g) (min_le_mk_sub ..)

lemma LeO.mul (h : x ≼ₙ y) (g : u ≼ₙ v) : x * u ≼ₙ y * v := add_le_add h g

lemma LtO.mul_leO (h : x ≺ₙ y) (g : u ≼ₙ v) (hv : v ≠ 0) : x * u ≺ₙ y * v := by
  have hs : mk y + mk v < mk x + mk v :=
    (add_lt_add_iff_left_of_ne_top (mk_eq_top_iff.not.mpr hv)).mpr h
  exact lt_of_lt_of_le hs (add_le_add le_rfl g)

lemma LeO.mul_ltO (h : x ≼ₙ y) (g : u ≺ₙ v) (hy : y ≠ 0) : x * u ≺ₙ y * v :=
  mul_comm x u ▸ mul_comm y v ▸ g.mul_leO h hy

lemma LtO.mul (h : x ≺ₙ y) (g : u ≺ₙ v) : x * u ≺ₙ y * v :=
  h.mul_leO g.le g.ne_zero

lemma LeO.pow (h : x ≼ₙ y) (n : ℕ) : x ^ n ≼ₙ y ^ n :=
  nsmul_le_nsmul_right h n

lemma LtO.pow (h : x ≺ₙ y) {n : ℕ} (hn : n ≠ 0) : x ^ n ≺ₙ y ^ n := by
  obtain (_|n) := n
  · exact (hn rfl).elim
  · rw [pow_succ, pow_succ]
    exact (h.le.pow n).mul_ltO h (pow_ne_zero n h.ne_zero)

/-! ### Limited numbers -/

lemma limited_iff : Limited x ↔ ∃ n : ℕ, |x| ≤ n := by
  simp [Limited, leO_iff]

lemma Limited.mono (hy : Limited y) (h : x ≼ₙ y) : Limited x := h.trans hy
lemma Limited.of_abs_le (hy : Limited y) (h : |x| ≤ |y|) : Limited x :=
  hy.mono (leO_of_abs_le h)
lemma Limited.of_le (hy : Limited y) (hx : 0 ≤ x) (h : x ≤ y) : Limited x :=
  hy.mono (leO_of_le hx h)

lemma limited_of_le_of_le (hx : Limited x) (hz : Limited z) (hxy : x ≤ y) (hyz : y ≤ z) :
    Limited y :=
  le_trans (le_min hx hz) (min_le_mk_of_le_of_le hxy hyz)

@[simp] lemma limited_zero : Limited (0 : K) := zero_leO
@[simp] lemma limited_one : Limited (1 : K) := LeO.rfl
@[simp] lemma limited_natCast (n : ℕ) : Limited (n : K) := mk_natCast_nonneg n
@[simp] lemma limited_intCast (n : ℤ) : Limited (n : K) := mk_intCast_nonneg n
@[simp] lemma limited_ofNat (n : ℕ) [n.AtLeastTwo] : Limited (ofNat(n) : K) :=
  le_of_eq (mk_ofNat.symm)

@[simp] lemma limited_neg : Limited (-x) ↔ Limited x := neg_leO
@[simp] lemma limited_abs : Limited |x| ↔ Limited x := abs_leO

lemma Limited.neg (h : Limited x) : Limited (-x) := limited_neg.mpr h
lemma Limited.abs (h : Limited x) : Limited |x| := limited_abs.mpr h
lemma Limited.add (h : Limited x) (g : Limited y) : Limited (x + y) := LeO.add h g
lemma Limited.sub (h : Limited x) (g : Limited y) : Limited (x - y) := LeO.sub h g
lemma Limited.mul (h : Limited x) (g : Limited y) : Limited (x * y) :=
  add_nonneg h g
lemma Limited.pow (h : Limited x) (n : ℕ) : Limited (x ^ n) := nsmul_nonneg h n
lemma Limited.mul_leO (h : Limited x) (g : y ≼ₙ z) : x * y ≼ₙ z :=
  le_trans g (le_add_of_nonneg_left h)
lemma Limited.mul_ltO (h : Limited x) (g : y ≺ₙ z) : x * y ≺ₙ z :=
  lt_of_lt_of_le g (le_add_of_nonneg_left h)

/-! ### Infinitesimals -/

lemma infinitesimal_iff : Infinitesimal x ↔ ∀ n : ℕ, n * |x| < 1 := by
  simp [Infinitesimal, ltO_iff]

lemma Infinitesimal.limited (h : Infinitesimal x) : Limited x := LtO.le h

lemma Infinitesimal.mono (hy : Infinitesimal y) (h : x ≼ₙ y) : Infinitesimal x :=
  h.trans_lt hy

@[simp] lemma infinitesimal_zero : Infinitesimal (0 : K) := zero_ltO.mpr one_ne_zero
@[simp] lemma not_infinitesimal_one : ¬ Infinitesimal (1 : K) := ltO_irrefl _
@[simp] lemma infinitesimal_neg : Infinitesimal (-x) ↔ Infinitesimal x := neg_ltO
@[simp] lemma infinitesimal_abs : Infinitesimal |x| ↔ Infinitesimal x := abs_ltO

lemma Infinitesimal.neg (h : Infinitesimal x) : Infinitesimal (-x) := infinitesimal_neg.mpr h
lemma Infinitesimal.abs (h : Infinitesimal x) : Infinitesimal |x| := infinitesimal_abs.mpr h
lemma Infinitesimal.add (h : Infinitesimal x) (g : Infinitesimal y) : Infinitesimal (x + y) :=
  LtO.add h g
lemma Infinitesimal.sub (h : Infinitesimal x) (g : Infinitesimal y) : Infinitesimal (x - y) :=
  LtO.sub h g
lemma Infinitesimal.mul (h : Infinitesimal x) (g : Infinitesimal y) : Infinitesimal (x * y) :=
  h.limited.mul_ltO g
lemma Limited.mul_infinitesimal (h : Limited x) (g : Infinitesimal y) :
    Infinitesimal (x * y) :=
  h.mul_ltO g
lemma Infinitesimal.mul_limited (h : Infinitesimal x) (g : Limited y) :
    Infinitesimal (x * y) :=
  mul_comm x y ▸ g.mul_infinitesimal h

/-! ### Positive unlimited numbers -/

lemma huge_iff : Huge x ↔ ∀ n : ℕ, n < x := by
  simp only [Huge, ltO_iff, abs_one, mul_one]
  exact ⟨fun h n => (h.2 n).trans_eq (abs_of_pos h.1),
    fun h => ⟨Nat.cast_zero (R := K) ▸ h 0, fun n => (h n).trans_le (le_abs_self x)⟩⟩

lemma not_huge : ¬ Huge x ↔ ∃ n : ℕ, x ≤ n := by rw [huge_iff]; simp

lemma huge_abs : Huge |x| ↔ ¬ Limited x := by
  simp only [Huge, Limited, ltO_abs, not_leO]
  exact ⟨And.right, fun h => ⟨abs_pos.mpr h.ne_zero, h⟩⟩

lemma limited_iff_not_huge : Limited x ↔ ¬ Huge x ∧ ¬ Huge (-x) := by
  rw [← not_not (a := Limited x), ← huge_abs, ← not_or]
  rcases le_total 0 x with h | h
  · rw [abs_of_nonneg h, or_iff_left (fun g => (neg_nonpos.mpr h).not_gt g.1)]
  · rw [abs_of_nonpos h, or_iff_right (fun g => h.not_gt g.1)]

lemma Huge.pos (h : Huge x) : 0 < x := h.1
lemma Huge.one_ltO (h : Huge x) : 1 ≺ₙ x := h.2
lemma Huge.one_lt (h : Huge x) : 1 < x := h.2.lt h.1.le
lemma Huge.not_limited (h : Huge x) : ¬ Limited x := not_leO.mpr h.2

lemma Limited.lt (h : Limited x) (g : Huge y) : x < y :=
  (LeO.trans_lt h g.2).lt g.1.le

lemma Huge.mono (h : Huge x) (g : x ≤ y) : Huge y :=
  huge_iff.mpr fun n => (huge_iff.mp h n).trans_le g

lemma Huge.add (h : Huge x) (g : Huge y) : Huge (x + y) :=
  h.mono (le_add_of_nonneg_right g.pos.le)

lemma Huge.sub_limited (h : Huge x) (g : Limited y) : Huge (x - y) :=
  huge_iff.mpr fun n => lt_sub_iff_add_lt.mpr (((limited_natCast n).add g).lt h)

lemma Huge.add_limited (h : Huge x) (g : Limited y) : Huge (x + y) :=
  sub_neg_eq_add x y ▸ h.sub_limited g.neg

lemma Huge.mul (h : Huge x) (g : Huge y) : Huge (x * y) :=
  h.mono (le_mul_of_one_le_right h.pos.le g.one_lt.le)

lemma mul_leO_mul_right (hz : z ≠ 0) : x * z ≼ₙ y * z ↔ x ≼ₙ y :=
  add_le_add_iff_left_of_ne_top (b := mk y) (c := mk x) (mk_eq_top_iff.not.mpr hz)

lemma mul_ltO_mul_right (hz : z ≠ 0) : x * z ≺ₙ y * z ↔ x ≺ₙ y :=
  add_lt_add_iff_left_of_ne_top (b := mk y) (c := mk x) (mk_eq_top_iff.not.mpr hz)

end Ring

/-! ### Division -/

section Field

variable {K : Type*} [Field K] [LinearOrder K] [IsStrictOrderedRing K]
variable {x y z u : K}

lemma limited_div (hy : y ≠ 0) : Limited (x / y) ↔ x ≼ₙ y := by
  rw [Limited, ← mul_leO_mul_right hy, div_mul_cancel₀ _ hy, one_mul]

lemma infinitesimal_div (hy : y ≠ 0) : Infinitesimal (x / y) ↔ x ≺ₙ y := by
  rw [Infinitesimal, ← mul_ltO_mul_right hy, div_mul_cancel₀ _ hy, one_mul]

lemma LeO.div_limited (h : x ≼ₙ y) : Limited (x / y) := by
  by_cases hy : y = 0
  · simp [hy]
  · exact (limited_div hy).mpr h

lemma LtO.div_infinitesimal (h : x ≺ₙ y) : Infinitesimal (x / y) :=
  (infinitesimal_div h.ne_zero).mpr h

lemma limited_inv (hx : x ≠ 0) : Limited x⁻¹ ↔ ¬ Infinitesimal x := by
  rw [← one_div, limited_div hx, Infinitesimal, not_ltO]

lemma infinitesimal_inv (hx : x ≠ 0) : Infinitesimal x⁻¹ ↔ ¬ Limited x := by
  rw [← one_div, infinitesimal_div hx, Limited, not_leO]

lemma huge_inv : Huge x⁻¹ ↔ 0 < x ∧ Infinitesimal x := by
  by_cases hx : x = 0
  · simp [hx, Huge]
  · rw [Huge, inv_pos, ← not_leO, ← Limited, limited_inv hx, not_not]

lemma Huge.infinitesimal_inv (h : Huge x) : Infinitesimal x⁻¹ :=
  (Langlands.infinitesimal_inv h.pos.ne').mpr h.not_limited

lemma Limited.div (hx : Limited x) (hy : ¬ Infinitesimal y) : Limited (x / y) :=
  (LeO.trans hx (not_ltO.mp hy)).div_limited

lemma LeO.inv (h : x ≼ₙ y) (hx : x ≠ 0) : y⁻¹ ≼ₙ x⁻¹ := by
  rw [← limited_div (inv_ne_zero hx), inv_div_inv]
  exact h.div_limited

lemma LtO.inv (h : x ≺ₙ y) (hx : x ≠ 0) : y⁻¹ ≺ₙ x⁻¹ := by
  rw [← infinitesimal_div (inv_ne_zero hx), inv_div_inv]
  exact h.div_infinitesimal

lemma LeO.div (h : x ≼ₙ y) (g : u ≼ₙ z) (hu : u ≠ 0) : x / z ≼ₙ y / u := by
  rw [div_eq_mul_inv, div_eq_mul_inv]
  exact h.mul (g.inv hu)

@[simp] lemma limited_ratCast (q : ℚ) : Limited (q : K) := mk_ratCast_nonneg q

end Field

end OAI.Analysis.Langlands
