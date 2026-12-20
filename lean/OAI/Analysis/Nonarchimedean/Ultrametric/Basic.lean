module

public import Mathlib.Analysis.Normed.Ring.Ultra
public import Mathlib.Analysis.Normed.MulAction

/-!
# Ultrametric norm estimates

* `Ultrametric`: concise lemmas for proving norm inequalities.
* `RelativelyClose u x y r`: two elements of norm at most `r` agree up to error
  `u * r`. When `‖1‖ ≤ 1` and `u ≥ 0`, such comparisons pass to products and
  finite sums at natural bounds.
-/

public section

namespace OAI.Analysis.Nonarchimedean.Ultrametric

variable {A E ι : Type*} {u v r s : ℝ}

section

variable [SeminormedAddCommGroup E] [IsUltrametricDist E] {x y z : E}

theorem add (hx : ‖x‖ ≤ r) (hy : ‖y‖ ≤ r) : ‖x + y‖ ≤ r :=
  (IsUltrametricDist.norm_add_le_max x y).trans (max_le hx hy)

theorem add_lt (hx : ‖x‖ < r) (hy : ‖y‖ < r) : ‖x + y‖ < r :=
  (IsUltrametricDist.norm_add_le_max x y).trans_lt (max_lt hx hy)

theorem sub (hx : ‖x‖ ≤ r) (hy : ‖y‖ ≤ r) : ‖x - y‖ ≤ r := by
  rw [sub_eq_add_neg]
  exact add hx ((norm_neg y).le.trans hy)

theorem sub_lt (hx : ‖x‖ < r) (hy : ‖y‖ < r) : ‖x - y‖ < r := by
  rw [sub_eq_add_neg]
  exact add_lt hx ((norm_neg y).trans_lt hy)

theorem trans (hxy : ‖x - y‖ ≤ r) (hyz : ‖y - z‖ ≤ r) : ‖x - z‖ ≤ r :=
  sub_add_sub_cancel x y z ▸ add hxy hyz

theorem trans_lt (hxy : ‖x - y‖ < r) (hyz : ‖y - z‖ < r) : ‖x - z‖ < r :=
  sub_add_sub_cancel x y z ▸ add_lt hxy hyz

theorem norm_le (h : ‖x - y‖ ≤ r) (hy : ‖y‖ ≤ r) : ‖x‖ ≤ r := by
  simpa only [sub_add_cancel] using add h hy

theorem norm_eq (h : ‖x - y‖ < ‖y‖) : ‖x‖ = ‖y‖ := by
  refine (norm_le h.le le_rfl).eq_of_not_lt ?_
  intro hxy
  have := sub_lt hxy h
  rw [sub_sub_cancel] at this
  exact lt_irrefl _ this

theorem norm_eq_of_le (h : ‖x - y‖ ≤ u * ‖y‖) (hu : u < 1) : ‖x‖ = ‖y‖ := by
  rcases (norm_nonneg y).eq_or_lt with hy | hy
  · refine le_antisymm (norm_le (h.trans ?_) le_rfl) (hy.ge.trans (norm_nonneg _))
    rw [← hy, mul_zero]
  · exact norm_eq (h.trans_lt (mul_lt_of_lt_one_left hy hu))

theorem sum {s : Finset ι} {x : ι → E} (hr : 0 ≤ r) (h : ∀ i ∈ s, ‖x i‖ ≤ r) :
    ‖∑ i ∈ s, x i‖ ≤ r :=
  IsUltrametricDist.norm_sum_le_of_forall_le_of_nonneg hr h

theorem sum_lt {s : Finset ι} {x : ι → E} (hr : 0 < r) (h : ∀ i ∈ s, ‖x i‖ < r) :
    ‖∑ i ∈ s, x i‖ < r := by
  rcases s.eq_empty_or_nonempty with rfl | hs
  · rwa [Finset.sum_empty, norm_zero]
  · obtain ⟨i, hi, hi'⟩ := IsUltrametricDist.exists_norm_finsetSum_le_of_nonempty hs x
    exact hi'.trans_lt (h i hi)

theorem tsum {x : ι → E} (hr : 0 ≤ r) (h : ∀ i, ‖x i‖ ≤ r) : ‖∑' i, x i‖ ≤ r :=
  IsUltrametricDist.norm_tsum_le_of_forall_le_of_nonneg hr h

end

theorem smul [SeminormedAddGroup A] [SeminormedAddGroup E] [SMulZeroClass A E]
    [IsBoundedSMul A E] {a : A} {x : E} (ha : ‖a‖ ≤ r) (hx : ‖x‖ ≤ s) :
    ‖a • x‖ ≤ r * s :=
  (norm_smul_le _ _).trans (mul_le_mul ha hx (norm_nonneg _) ((norm_nonneg _).trans ha))

theorem mul [NonUnitalSeminormedRing A] {x y : A} (hx : ‖x‖ ≤ r) (hy : ‖y‖ ≤ s) :
    ‖x * y‖ ≤ r * s :=
  (norm_mul_le _ _).trans (mul_le_mul hx hy (norm_nonneg _) ((norm_nonneg _).trans hx))

theorem pow [SeminormedRing A] (h1 : ‖(1 : A)‖ ≤ 1) {x : A} (hx : ‖x‖ ≤ r) (n : ℕ) :
    ‖x ^ n‖ ≤ r ^ n := by
  induction n with
  | zero => rwa [pow_zero, pow_zero]
  | succ n ih => rw [pow_succ, pow_succ]; exact mul ih hx

theorem prod [SeminormedCommRing A] (h1 : ‖(1 : A)‖ ≤ 1) {s : Finset ι}
    {x : ι → A} {r : ι → ℝ} (h : ∀ i ∈ s, ‖x i‖ ≤ r i) :
    ‖∏ i ∈ s, x i‖ ≤ ∏ i ∈ s, r i := by
  induction s using Finset.cons_induction with
  | empty => rwa [Finset.prod_empty, Finset.prod_empty]
  | cons i s _ ih =>
    rw [Finset.prod_cons, Finset.prod_cons]
    exact mul (h i (Finset.mem_cons_self _ _)) (ih fun j hj ↦ h j (Finset.mem_cons_of_mem hj))

/-- Agreement within a factor `u` at bound `r`. -/
structure RelativelyClose [SeminormedAddCommGroup E] (u : ℝ) (x y : E) (r : ℝ) : Prop where
  left : ‖x‖ ≤ r
  right : ‖y‖ ≤ r
  error : ‖x - y‖ ≤ u * r

namespace RelativelyClose

section
variable [SeminormedAddCommGroup E] {x y z w : E}

theorem nonneg (h : RelativelyClose u x y r) : 0 ≤ r :=
  (norm_nonneg _).trans h.left

theorem symm (h : RelativelyClose u x y r) : RelativelyClose u y x r :=
  ⟨h.right, h.left, (norm_sub_rev y x).le.trans h.error⟩

theorem refl (hu : 0 ≤ u) (hx : ‖x‖ ≤ r) : RelativelyClose u x x r := by
  refine ⟨hx, hx, ?_⟩
  rw [sub_self, norm_zero]
  exact mul_nonneg hu ((norm_nonneg _).trans hx)

theorem zero (hu : 0 ≤ u) (hr : 0 ≤ r) : RelativelyClose u (0 : E) 0 r :=
  refl hu (by rwa [norm_zero])

theorem mono (h : RelativelyClose u x y r) (hu : 0 ≤ u) (hrs : r ≤ s) : RelativelyClose u x y s :=
  ⟨h.left.trans hrs, h.right.trans hrs, h.error.trans (mul_le_mul_of_nonneg_left hrs hu)⟩

theorem of_le (h : RelativelyClose u x y r) (hu : u ≤ v) : RelativelyClose v x y r :=
  ⟨h.left, h.right, h.error.trans (mul_le_mul_of_nonneg_right hu h.nonneg)⟩

theorem neg (h : RelativelyClose u x y r) : RelativelyClose u (-x) (-y) r := by
  refine ⟨(norm_neg x).le.trans h.left, (norm_neg y).le.trans h.right, ?_⟩
  rw [neg_sub_neg]
  exact h.symm.error

variable [IsUltrametricDist E]

theorem of_right (hu : u ≤ 1) (hy : ‖y‖ ≤ r) (he : ‖x - y‖ ≤ u * r) : RelativelyClose u x y r :=
  ⟨Ultrametric.norm_le (he.trans (mul_le_of_le_one_left ((norm_nonneg _).trans hy) hu)) hy, hy, he⟩

theorem of_left (hu : u ≤ 1) (hx : ‖x‖ ≤ r) (he : ‖x - y‖ ≤ u * r) : RelativelyClose u x y r :=
  (of_right hu hx ((norm_sub_rev y x).le.trans he)).symm

theorem trans (hx : RelativelyClose u x y r) (hy : RelativelyClose u y z r) : RelativelyClose u x z r :=
  ⟨hx.left, hy.right, Ultrametric.trans hx.error hy.error⟩

theorem add (hx : RelativelyClose u x y r) (hz : RelativelyClose u z w r) :
    RelativelyClose u (x + z) (y + w) r := by
  refine ⟨Ultrametric.add hx.left hz.left, Ultrametric.add hx.right hz.right, ?_⟩
  rw [add_sub_add_comm]
  exact Ultrametric.add hx.error hz.error

theorem sub (hx : RelativelyClose u x y r) (hz : RelativelyClose u z w r) :
    RelativelyClose u (x - z) (y - w) r := by
  rw [sub_eq_add_neg, sub_eq_add_neg]
  exact add hx hz.neg

theorem sum (hu : 0 ≤ u) (hr : 0 ≤ r) {s : Finset ι} {x y : ι → E}
    (h : ∀ i ∈ s, RelativelyClose u (x i) (y i) r) :
    RelativelyClose u (∑ i ∈ s, x i) (∑ i ∈ s, y i) r := by
  refine ⟨Ultrametric.sum hr fun i hi ↦ (h i hi).left,
    Ultrametric.sum hr fun i hi ↦ (h i hi).right, ?_⟩
  rw [← Finset.sum_sub_distrib]
  exact Ultrametric.sum (mul_nonneg hu hr) fun i hi ↦ (h i hi).error

theorem tsum (hu : 0 ≤ u) (hr : 0 ≤ r) {x y : ι → E} (hx : Summable x) (hy : Summable y)
    (h : ∀ i, RelativelyClose u (x i) (y i) r) [T2Space E] :
    RelativelyClose u (∑' i, x i) (∑' i, y i) r := by
  refine ⟨Ultrametric.tsum hr fun i ↦ (h i).left, Ultrametric.tsum hr fun i ↦ (h i).right, ?_⟩
  rw [← hx.tsum_sub hy]
  exact Ultrametric.tsum (mul_nonneg hu hr) fun i ↦ (h i).error

theorem norm_eq (hu : u < 1) (h : RelativelyClose u x y ‖y‖) : ‖x‖ = ‖y‖ :=
  Ultrametric.norm_eq_of_le h.error hu

theorem smul [SeminormedRing A] [Module A E] [IsBoundedSMul A E] {a b : A}
    (ha : RelativelyClose u a b r) (hx : RelativelyClose u x y s) :
    RelativelyClose u (a • x) (b • y) (r * s) := by
  refine ⟨Ultrametric.smul ha.left hx.left, Ultrametric.smul ha.right hx.right,
    Ultrametric.trans (y := b • x) ?_ ?_⟩
  · rw [← sub_smul, ← mul_assoc]
    exact Ultrametric.smul ha.error hx.left
  · rw [← smul_sub, mul_left_comm u r]
    exact Ultrametric.smul ha.right hx.error

end

theorem mul [SeminormedRing A] [IsUltrametricDist A] {a b x y : A}
    (ha : RelativelyClose u a b r) (hx : RelativelyClose u x y s) :
    RelativelyClose u (a * x) (b * y) (r * s) :=
  smul ha hx

theorem one [SeminormedRing A] (h1 : ‖(1 : A)‖ ≤ 1) (hu : 0 ≤ u) :
    RelativelyClose u (1 : A) 1 1 :=
  refl hu h1

theorem pow [SeminormedRing A] [IsUltrametricDist A] (h1 : ‖(1 : A)‖ ≤ 1)
    (hu : 0 ≤ u) {x y : A} (h : RelativelyClose u x y r) (n : ℕ) :
    RelativelyClose u (x ^ n) (y ^ n) (r ^ n) := by
  induction n with
  | zero => rw [pow_zero, pow_zero, pow_zero]; exact one h1 hu
  | succ n ih => rw [pow_succ, pow_succ, pow_succ]; exact mul ih h

theorem prod [SeminormedCommRing A] [IsUltrametricDist A] (h1 : ‖(1 : A)‖ ≤ 1)
    (hu : 0 ≤ u) {s : Finset ι} {x y : ι → A} {r : ι → ℝ}
    (h : ∀ i ∈ s, RelativelyClose u (x i) (y i) (r i)) :
    RelativelyClose u (∏ i ∈ s, x i) (∏ i ∈ s, y i) (∏ i ∈ s, r i) := by
  induction s using Finset.cons_induction with
  | empty => rw [Finset.prod_empty, Finset.prod_empty, Finset.prod_empty]; exact one h1 hu
  | cons i s _ ih =>
    rw [Finset.prod_cons, Finset.prod_cons, Finset.prod_cons]
    exact mul (h i (Finset.mem_cons_self _ _)) (ih fun j hj ↦ h j (Finset.mem_cons_of_mem hj))

theorem inv [NormedDivisionRing A] [IsUltrametricDist A] {x y : A}
    (hu : u < 1) (h : RelativelyClose u x y ‖y‖) : RelativelyClose u x⁻¹ y⁻¹ ‖y‖⁻¹ := by
  refine of_right hu.le (norm_inv y).le ?_
  have he := h.norm_eq hu
  by_cases hy : y = 0
  · subst y; rw [norm_zero, norm_eq_zero] at he; simp [he]
  have hx : x ≠ 0 := norm_ne_zero_iff.mp (he ▸ norm_ne_zero_iff.mpr hy)
  rw [inv_sub_inv' hx hy, norm_mul, norm_mul, norm_inv, norm_inv, he]
  apply mul_le_mul_of_nonneg_right _ (inv_nonneg.mpr (norm_nonneg _))
  rw [inv_mul_le_iff₀ (norm_pos_iff.mpr hy), mul_comm]
  exact h.symm.error

end RelativelyClose

theorem mul_sub [SeminormedRing A] [IsUltrametricDist A] {a b x y : A}
    (ha : ‖a‖ ≤ r) (hy : ‖y‖ ≤ s) (hab : ‖a - b‖ ≤ u * r) (hxy : ‖x - y‖ ≤ u * s) :
    ‖a * x - b * y‖ ≤ u * (r * s) := by
  apply trans (y := a * y)
  · rw [← _root_.mul_sub, mul_left_comm u r]
    exact mul ha hxy
  · rw [← sub_mul, ← mul_assoc]
    exact mul hab hy

theorem prod_sub [SeminormedCommRing A] [IsUltrametricDist A] (h1 : ‖(1 : A)‖ ≤ 1)
    (hu : 0 ≤ u) {s : Finset ι} {x y : ι → A} {r : ι → ℝ}
    (hx : ∀ i ∈ s, ‖x i‖ ≤ r i) (hy : ∀ i ∈ s, ‖y i‖ ≤ r i)
    (he : ∀ i ∈ s, ‖x i - y i‖ ≤ u * r i) :
    ‖(∏ i ∈ s, x i) - ∏ i ∈ s, y i‖ ≤ u * ∏ i ∈ s, r i :=
  (RelativelyClose.prod h1 hu fun i hi ↦ ⟨hx i hi, hy i hi, he i hi⟩).error

theorem pow_sub [SeminormedRing A] [IsUltrametricDist A] (h1 : ‖(1 : A)‖ ≤ 1)
    (hu : 0 ≤ u) {x y : A} (hx : ‖x‖ ≤ r) (hy : ‖y‖ ≤ r) (he : ‖x - y‖ ≤ u * r) (n : ℕ) :
    ‖x ^ n - y ^ n‖ ≤ u * r ^ n :=
  (RelativelyClose.pow h1 hu ⟨hx, hy, he⟩ n).error

end OAI.Analysis.Nonarchimedean.Ultrametric
