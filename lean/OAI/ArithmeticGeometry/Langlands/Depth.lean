module

public import Mathlib.Analysis.SpecialFunctions.Pow.Real
public import Mathlib.Analysis.Normed.Group.Ultra

/-!
# Depth predicates

Write `Deep p x d` to say that the depth (= negative base-`p` logarithm
of the norm) is **at least** `d`. We use only ordinary real bounds;
`Deep` to every depth means norm zero. This interface helps avoid
case splits for zeros and arithmetic over infinities.

Most combinators have a dot style (e.g. `hx.add hy` at a common depth,
`hx.add_min hy` at the lesser depth, `hx.mul hy` at sum depth,
`hx.mono le` to weaken a depth bound).
-/

@[expose] public section

noncomputable section

namespace OAI.ArithmeticGeometry.Langlands

variable {p : ℕ} {d e : ℝ} {R S : Type*}

/-- Depth `d` corresponds to radius `p ^ (-d)`. -/
def pRad (p : ℕ) (d : ℝ) : ℝ := (p : ℝ) ^ (-d)

@[simp] lemma pRad_zero (p : ℕ) : pRad p 0 = 1 := by simp [pRad]

lemma pRad_nonneg (p : ℕ) (d : ℝ) : 0 ≤ pRad p d := Real.rpow_nonneg (Nat.cast_nonneg p) _

lemma pRad_neg (p : ℕ) (d : ℝ) : pRad p (-d) = (pRad p d)⁻¹ :=
  Real.rpow_neg (Nat.cast_nonneg p) _

section

variable (p) [Fact p.Prime]

private lemma one_lt : 1 < (p : ℝ) := Nat.one_lt_cast.mpr (Nat.Prime.one_lt Fact.out)

private lemma ppos : 0 < (p : ℝ) := zero_lt_one.trans (one_lt p)

lemma pRad_pos (d : ℝ) : 0 < pRad p d := Real.rpow_pos_of_pos (ppos p) _

lemma pRad_strictAnti : StrictAnti (pRad p) :=
  fun _ _ h => Real.rpow_lt_rpow_of_exponent_lt (one_lt p) (neg_lt_neg h)

lemma pRad_add (d e : ℝ) : pRad p (d + e) = pRad p d * pRad p e := by
  unfold pRad
  rw [neg_add, Real.rpow_add (ppos p)]

lemma log_pRad (d : ℝ) : Real.log (pRad p d) = -d * Real.log p :=
  Real.log_rpow (ppos p) _

lemma pRad_log {r : ℝ} (hr : 0 < r) : pRad p (-(Real.log r / Real.log p)) = r := by
  apply Real.log_injOn_pos (pRad_pos p _) hr
  rw [log_pRad, neg_neg, div_mul_cancel₀ _ (Real.log_pos (one_lt p)).ne']

lemma exists_pRad_eq {r : ℝ} (hr : 0 < r) : ∃ d, pRad p d = r := ⟨_, pRad_log p hr⟩

lemma exists_le_pRad (r : ℝ) : ∃ d, r ≤ pRad p d := by
  obtain ⟨d, hd⟩ := exists_pRad_eq p (r := max r 1) (lt_max_of_lt_right zero_lt_one)
  exact ⟨d, (le_max_left _ _).trans hd.ge⟩

variable {p}

@[simp] lemma pRad_le_pRad : pRad p d ≤ pRad p e ↔ e ≤ d :=
  (pRad_strictAnti p).le_iff_ge

@[simp] lemma pRad_lt_pRad : pRad p d < pRad p e ↔ e < d :=
  (pRad_strictAnti p).lt_iff_gt

@[simp] lemma pRad_inj : pRad p d = pRad p e ↔ d = e :=
  (pRad_strictAnti p).injective.eq_iff

end

section

variable [Norm R] [Norm S] {x : R} {y : S}

/-- The element has depth at least `d`. -/
def Deep (p : ℕ) (x : R) (d : ℝ) : Prop := ‖x‖ ≤ pRad p d

/-- The element has depth at most `d`. -/
def Shallow (p : ℕ) (x : R) (d : ℝ) : Prop := pRad p d ≤ ‖x‖

/-- The element has depth exactly `d`. -/
def Depth (p : ℕ) (x : R) (d : ℝ) : Prop := ‖x‖ = pRad p d

lemma Deep.norm_le (h : Deep p x d) : ‖x‖ ≤ pRad p d := h

lemma Shallow.le_norm (h : Shallow p x d) : pRad p d ≤ ‖x‖ := h

lemma Depth.norm_eq (h : Depth p x d) : ‖x‖ = pRad p d := h

lemma Depth.deep (h : Depth p x d) : Deep p x d := h.norm_eq.le

lemma Depth.shallow (h : Depth p x d) : Shallow p x d := h.norm_eq.ge

lemma Deep.depth (h : Deep p x d) (h' : Shallow p x d) : Depth p x d :=
  h.norm_le.antisymm h'

lemma deep_zero_iff : Deep p x 0 ↔ ‖x‖ ≤ 1 := by rw [Deep, pRad_zero]

lemma shallow_zero_iff : Shallow p x 0 ↔ 1 ≤ ‖x‖ := by rw [Shallow, pRad_zero]

lemma depth_zero_iff : Depth p x 0 ↔ ‖x‖ = 1 := by rw [Depth, pRad_zero]

lemma Deep.of_norm_le (h : Deep p x d) (hy : ‖y‖ ≤ ‖x‖) : Deep p y d := hy.trans h

lemma Shallow.of_norm_le (h : Shallow p x d) (hy : ‖x‖ ≤ ‖y‖) : Shallow p y d :=
  h.le_norm.trans hy

lemma Depth.of_norm_eq (h : Depth p x d) (hy : ‖y‖ = ‖x‖) : Depth p y d := hy.trans h

lemma deep_or_shallow : Deep p x d ∨ Shallow p x d := le_total _ _

lemma not_deep : ¬Deep p x d ↔ pRad p d < ‖x‖ := not_le

lemma not_shallow : ¬Shallow p x d ↔ ‖x‖ < pRad p d := not_le

lemma Deep.norm_le_norm (h : Deep p x d) (h' : Shallow p y d) : ‖x‖ ≤ ‖y‖ :=
  h.norm_le.trans h'

lemma exists_deep (p : ℕ) [Fact p.Prime] (x : R) : ∃ d, Deep p x d := exists_le_pRad p _

variable [Fact p.Prime]

lemma Deep.mono (h : Deep p x d) (he : e ≤ d) : Deep p x e :=
  h.norm_le.trans (pRad_le_pRad.mpr he)

lemma Shallow.mono (h : Shallow p x d) (he : d ≤ e) : Shallow p x e :=
  (pRad_le_pRad.mpr he).trans h

lemma Deep.le (h : Deep p x d) (h' : Shallow p x e) : d ≤ e :=
  pRad_le_pRad.mp (h'.le_norm.trans h)

lemma Depth.unique (h : Depth p x d) (h' : Depth p x e) : d = e :=
  pRad_inj.mp (h.norm_eq.symm.trans h')

lemma Depth.deep_iff (h : Depth p x d) : Deep p x e ↔ e ≤ d :=
  ⟨fun h' => h'.le h.shallow, h.deep.mono⟩

lemma Depth.shallow_iff (h : Depth p x d) : Shallow p x e ↔ d ≤ e :=
  ⟨h.deep.le, h.shallow.mono⟩

lemma Depth.depth_iff (h : Depth p x d) : Depth p x e ↔ d = e :=
  ⟨h.unique, fun he => he ▸ h⟩

lemma Deep.norm_lt_norm (h : Deep p x d) (h' : Shallow p y e) (hde : e < d) : ‖x‖ < ‖y‖ :=
  (h.norm_le.trans_lt (pRad_lt_pRad.mpr hde)).trans_le h'

lemma Shallow.norm_pos (h : Shallow p x d) : 0 < ‖x‖ := (pRad_pos p _).trans_le h

end

section

variable [SeminormedAddCommGroup R] {x y z : R}

@[simp] lemma deep_zero : Deep p (0 : R) d := norm_zero.trans_le (pRad_nonneg p _)

@[simp] lemma deep_neg : Deep p (-x) d ↔ Deep p x d := by
  unfold Deep
  rw [norm_neg]

lemma Deep.neg (h : Deep p x d) : Deep p (-x) d := deep_neg.mpr h

lemma deep_sub_comm : Deep p (x - y) d ↔ Deep p (y - x) d := by
  rw [← neg_sub, deep_neg]

lemma Deep.symm (h : Deep p (x - y) d) : Deep p (y - x) d := deep_sub_comm.mp h

@[simp] lemma shallow_neg : Shallow p (-x) d ↔ Shallow p x d := by
  unfold Shallow
  rw [norm_neg]

lemma Shallow.neg (h : Shallow p x d) : Shallow p (-x) d := shallow_neg.mpr h

lemma shallow_sub_comm : Shallow p (x - y) d ↔ Shallow p (y - x) d := by
  rw [← neg_sub, shallow_neg]

lemma Shallow.symm (h : Shallow p (x - y) d) : Shallow p (y - x) d := shallow_sub_comm.mp h

@[simp] lemma depth_neg : Depth p (-x) d ↔ Depth p x d := by
  unfold Depth
  rw [norm_neg]

lemma Depth.neg (h : Depth p x d) : Depth p (-x) d := depth_neg.mpr h

lemma depth_sub_comm : Depth p (x - y) d ↔ Depth p (y - x) d := by
  rw [← neg_sub, depth_neg]

lemma Depth.symm (h : Depth p (x - y) d) : Depth p (y - x) d := depth_sub_comm.mp h

variable [Fact p.Prime]

lemma Shallow.ne_zero (h : Shallow p x d) : x ≠ 0 := fun h' =>
  h.norm_pos.ne' (h' ▸ norm_zero)

lemma Depth.ne_zero (h : Depth p x d) : x ≠ 0 := h.shallow.ne_zero

@[simp] lemma not_shallow_zero : ¬Shallow p (0 : R) d := fun h => h.ne_zero rfl
@[simp] lemma not_depth_zero : ¬Depth p (0 : R) d := fun h => h.ne_zero rfl

end

section

variable [NormedAddCommGroup R] {x : R}

lemma exists_depth (p : ℕ) [Fact p.Prime] (hx : x ≠ 0) : ∃ d, Depth p x d := by
  obtain ⟨d, hd⟩ := exists_pRad_eq p (norm_pos_iff.mpr hx)
  exact ⟨d, hd.symm⟩

lemma eq_zero_of_forall_deep [Fact p.Prime] (h : ∀ d, Deep p x d) : x = 0 := by
  by_contra hx
  obtain ⟨d, hd⟩ := exists_depth p hx
  obtain ⟨e, he⟩ := exists_gt d
  exact he.not_ge ((h e).le hd.shallow)

end

section

variable [SeminormedAddCommGroup R] [IsUltrametricDist R] {x y z : R}

lemma Deep.add (hx : Deep p x d) (hy : Deep p y d) : Deep p (x + y) d :=
  (IsUltrametricDist.norm_add_le_max x y).trans (max_le hx hy)

lemma Deep.sub (hx : Deep p x d) (hy : Deep p y d) : Deep p (x - y) d := by
  rw [sub_eq_add_neg]
  exact hx.add hy.neg

lemma Deep.trans (h : Deep p (x - y) d) (h' : Deep p (y - z) d) : Deep p (x - z) d := by
  simpa only [sub_add_sub_cancel] using h.add h'

lemma deep_sum {ι : Type*} {s : Finset ι} {f : ι → R} (h : ∀ i ∈ s, Deep p (f i) d) :
    Deep p (∑ i ∈ s, f i) d :=
  s.sum_induction f (Deep p · d) (fun _ _ => Deep.add) deep_zero h

variable [Fact p.Prime]

lemma Deep.add_min (hx : Deep p x d) (hy : Deep p y e) : Deep p (x + y) (min d e) :=
  (hx.mono (min_le_left _ _)).add (hy.mono (min_le_right _ _))

lemma Deep.sub_min (hx : Deep p x d) (hy : Deep p y e) : Deep p (x - y) (min d e) :=
  (hx.mono (min_le_left _ _)).sub (hy.mono (min_le_right _ _))

lemma Shallow.norm_add_eq (hx : Shallow p x d) (hy : Deep p y e) (hlt : d < e) :
    ‖x + y‖ = ‖x‖ := by
  have h := hy.norm_lt_norm hx hlt
  exact (IsUltrametricDist.norm_add_eq_max_of_norm_ne_norm h.ne').trans (max_eq_left h.le)

lemma Shallow.add (hx : Shallow p x d) (hy : Deep p y e) (hlt : d < e) : Shallow p (x + y) d :=
  hx.of_norm_le (hx.norm_add_eq hy hlt).ge

lemma Shallow.sub (hx : Shallow p x d) (hy : Deep p y e) (hlt : d < e) : Shallow p (x - y) d := by
  rw [sub_eq_add_neg]
  exact hx.add hy.neg hlt

lemma Shallow.of_sub (hx : Shallow p x d) (hy : Deep p (y - x) e) (hlt : d < e) :
    Shallow p y d := by
  simpa only [add_sub_cancel] using hx.add hy hlt

lemma Depth.add (hx : Depth p x d) (hy : Deep p y e) (hlt : d < e) : Depth p (x + y) d :=
  hx.of_norm_eq (hx.shallow.norm_add_eq hy hlt)

lemma Depth.sub (hx : Depth p x d) (hy : Deep p y e) (hlt : d < e) : Depth p (x - y) d := by
  rw [sub_eq_add_neg]
  exact hx.add hy.neg hlt

lemma Depth.of_sub (hx : Depth p x d) (hy : Deep p (y - x) e) (hlt : d < e) : Depth p y d := by
  simpa only [add_sub_cancel] using hx.add hy hlt

end

section

variable [SeminormedRing R]

lemma depth_one [NormOneClass R] : Depth p (1 : R) 0 := depth_zero_iff.mpr norm_one
lemma deep_one [NormOneClass R] : Deep p (1 : R) 0 := depth_one.deep
lemma shallow_one [NormOneClass R] : Shallow p (1 : R) 0 := depth_one.shallow

variable [Fact p.Prime] {x y : R}

lemma Deep.mul (hx : Deep p x d) (hy : Deep p y e) : Deep p (x * y) (d + e) := by
  rw [Deep, pRad_add]
  exact (norm_mul_le x y).trans (mul_le_mul hx hy (norm_nonneg _) (pRad_nonneg _ _))

lemma Deep.mul_of_zero (hx : Deep p x d) (hy : Deep p y 0) : Deep p (x * y) d := by
  simpa only [add_zero] using hx.mul hy

lemma Deep.mul_of_zero_left (hx : Deep p x 0) (hy : Deep p y d) : Deep p (x * y) d := by
  simpa only [zero_add] using hx.mul hy

lemma Shallow.cancel_left (h : Shallow p (x * y) d) (hx : Deep p x e) : Shallow p y (d - e) := by
  apply le_of_mul_le_mul_left _ (pRad_pos p e)
  rw [← pRad_add, add_sub_cancel]
  exact (h.le_norm.trans (norm_mul_le _ _)).trans (mul_le_mul_of_nonneg_right hx (norm_nonneg _))

lemma Shallow.cancel_right (h : Shallow p (x * y) d) (hy : Deep p y e) : Shallow p x (d - e) := by
  apply le_of_mul_le_mul_right _ (pRad_pos p e)
  rw [← pRad_add, sub_add_cancel]
  exact (h.le_norm.trans (norm_mul_le _ _)).trans (mul_le_mul_of_nonneg_left hy (norm_nonneg _))

variable [NormMulClass R]

lemma Shallow.mul (hx : Shallow p x d) (hy : Shallow p y e) : Shallow p (x * y) (d + e) := by
  rw [Shallow, pRad_add, norm_mul]
  exact mul_le_mul hx hy (pRad_nonneg _ _) (norm_nonneg _)

lemma Depth.mul (hx : Depth p x d) (hy : Depth p y e) : Depth p (x * y) (d + e) :=
  (hx.deep.mul hy.deep).depth (hx.shallow.mul hy.shallow)

lemma Deep.cancel_left (h : Deep p (x * y) d) (hx : Shallow p x e) : Deep p y (d - e) := by
  apply le_of_mul_le_mul_left _ (pRad_pos p e)
  rw [← pRad_add, add_sub_cancel]
  rw [Deep, norm_mul] at h
  exact (mul_le_mul_of_nonneg_right hx (norm_nonneg _)).trans h

lemma Deep.cancel_right (h : Deep p (x * y) d) (hy : Shallow p y e) : Deep p x (d - e) := by
  apply le_of_mul_le_mul_right _ (pRad_pos p e)
  rw [← pRad_add, sub_add_cancel]
  rw [Deep, norm_mul] at h
  exact (mul_le_mul_of_nonneg_left hy (norm_nonneg _)).trans h

lemma Depth.cancel_left (h : Depth p (x * y) d) (hx : Depth p x e) : Depth p y (d - e) :=
  (h.deep.cancel_left hx.shallow).depth (h.shallow.cancel_left hx.deep)

lemma Depth.cancel_right (h : Depth p (x * y) d) (hy : Depth p y e) : Depth p x (d - e) :=
  (h.deep.cancel_right hy.shallow).depth (h.shallow.cancel_right hy.deep)

end

section

variable [SeminormedRing R] [NormOneClass R] [Fact p.Prime] {x : R}

lemma Deep.pow (hx : Deep p x d) (n : ℕ) : Deep p (x ^ n) (n * d) := by
  induction n with
  | zero =>
    rw [pow_zero, Nat.cast_zero, zero_mul]
    exact deep_one
  | succ n ih =>
    rw [pow_succ, Nat.cast_succ, add_mul, one_mul]
    exact ih.mul hx

lemma Shallow.pow [NormMulClass R] (hx : Shallow p x d) (n : ℕ) : Shallow p (x ^ n) (n * d) := by
  induction n with
  | zero =>
    rw [pow_zero, Nat.cast_zero, zero_mul]
    exact shallow_one
  | succ n ih =>
    rw [pow_succ, Nat.cast_succ, add_mul, one_mul]
    exact ih.mul hx

lemma Depth.pow [NormMulClass R] (hx : Depth p x d) (n : ℕ) : Depth p (x ^ n) (n * d) := by
  induction n with
  | zero =>
    rw [pow_zero, Nat.cast_zero, zero_mul]
    exact depth_one
  | succ n ih =>
    rw [pow_succ, Nat.cast_succ, add_mul, one_mul]
    exact ih.mul hx

lemma Deep.pow_zero (hx : Deep p x 0) (n : ℕ) : Deep p (x ^ n) 0 := by
  simpa only [mul_zero] using hx.pow n

end

section

variable [SeminormedCommRing R] [NormOneClass R] [Fact p.Prime] {ι : Type*}
    {s : Finset ι} {f : ι → R} {w : ι → ℝ}

lemma deep_prod (h : ∀ i ∈ s, Deep p (f i) (w i)) :
    Deep p (∏ i ∈ s, f i) (∑ i ∈ s, w i) := by
  classical
  induction s using Finset.induction with
  | empty => simpa only [Finset.prod_empty, Finset.sum_empty] using deep_one
  | @insert a s ha ih =>
    rw [Finset.prod_insert ha, Finset.sum_insert ha]
    exact (h _ (Finset.mem_insert_self _ _)).mul
      (ih fun i hi => h i (Finset.mem_insert_of_mem hi))

lemma shallow_prod [NormMulClass R] (h : ∀ i ∈ s, Shallow p (f i) (w i)) :
    Shallow p (∏ i ∈ s, f i) (∑ i ∈ s, w i) := by
  classical
  induction s using Finset.induction with
  | empty => simpa only [Finset.prod_empty, Finset.sum_empty] using shallow_one
  | @insert a s ha ih =>
    rw [Finset.prod_insert ha, Finset.sum_insert ha]
    exact (h _ (Finset.mem_insert_self _ _)).mul
      (ih fun i hi => h i (Finset.mem_insert_of_mem hi))

lemma depth_prod [NormMulClass R] (h : ∀ i ∈ s, Depth p (f i) (w i)) :
    Depth p (∏ i ∈ s, f i) (∑ i ∈ s, w i) := by
  classical
  induction s using Finset.induction with
  | empty => simpa only [Finset.prod_empty, Finset.sum_empty] using depth_one
  | @insert a s ha ih =>
    rw [Finset.prod_insert ha, Finset.sum_insert ha]
    exact (h _ (Finset.mem_insert_self _ _)).mul
      (ih fun i hi => h i (Finset.mem_insert_of_mem hi))

end

section

variable [NormedDivisionRing R] [Fact p.Prime] {x y : R}

lemma Shallow.inv (hx : Shallow p x d) : Deep p x⁻¹ (-d) := by
  rw [Deep, pRad_neg, norm_inv]
  simpa only [one_div] using one_div_le_one_div_of_le (pRad_pos p _) hx

omit [Fact p.Prime] in
lemma Deep.inv (hx : Deep p x d) (h : x ≠ 0) : Shallow p x⁻¹ (-d) := by
  rw [Shallow, pRad_neg, norm_inv]
  simpa only [one_div] using one_div_le_one_div_of_le (norm_pos_iff.mpr h) hx

lemma Depth.inv (hx : Depth p x d) : Depth p x⁻¹ (-d) :=
  hx.shallow.inv.depth (hx.deep.inv hx.ne_zero)

lemma Deep.div (hx : Deep p x d) (hy : Shallow p y e) : Deep p (x / y) (d - e) := by
  rw [div_eq_mul_inv, sub_eq_add_neg]
  exact hx.mul hy.inv

lemma Shallow.div (hx : Shallow p x d) (hy : Deep p y e) (hy' : y ≠ 0) :
    Shallow p (x / y) (d - e) := by
  rw [div_eq_mul_inv, sub_eq_add_neg]
  exact hx.mul (hy.inv hy')

lemma Depth.div (hx : Depth p x d) (hy : Depth p y e) : Depth p (x / y) (d - e) := by
  rw [div_eq_mul_inv, sub_eq_add_neg]
  exact hx.mul hy.inv

lemma Depth.zpow (hx : Depth p x d) (n : ℤ) : Depth p (x ^ n) (n * d) := by
  cases n with
  | ofNat n => simpa using hx.pow n
  | negSucc n =>
    change Depth p (x ^ (-((n + 1 : ℕ) : ℤ))) ((-((n + 1 : ℕ) : ℤ) : ℤ) * d)
    rw [zpow_neg, zpow_natCast, Int.cast_neg, Int.cast_natCast, neg_mul]
    exact (hx.pow (n + 1)).inv

end

end OAI.ArithmeticGeometry.Langlands
