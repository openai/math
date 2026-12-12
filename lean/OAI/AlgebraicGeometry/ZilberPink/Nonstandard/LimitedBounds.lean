module

public import OAI.AlgebraicGeometry.ZilberPink.Nonstandard.Limited

/-!
# Limited, Tiny, Huge
-/

@[expose] public section

noncomputable section

namespace OAI.AlgebraicGeometry.ZilberPink.Nonstandard

open ArchimedeanClass

section
variable [M : World] [Arith M] {x y z : ★ ℝ}

theorem limited_iff_mk : Limited x ↔ 0 ≤ mk x := by
  rw [← mk_one, mk_le_mk]
  simp [Limited]

theorem tiny_iff_mk : Tiny x ↔ 0 < mk x := by
  rw [← mk_one, ← not_le, mk_le_mk_iff_ratCast]
  simp [Tiny]

@[simp] theorem limited_abs : Limited |x| ↔ Limited x := by
  simp only [limited_iff_mk, mk_abs]

protected theorem Limited.abs (hx : Limited x) : Limited |x| :=
  limited_abs.mpr hx

@[simp] theorem limited_neg : Limited (-x) ↔ Limited x := by
  simp only [limited_iff_mk, mk_neg]

protected theorem Limited.neg (hx : Limited x) : Limited (-x) :=
  limited_neg.mpr hx

@[simp] protected theorem Limited.zero : Limited 0 := by
  simp [limited_iff_mk]

protected theorem Limited.add (hx : Limited x) (hy : Limited y) : Limited (x + y) := by
  rw [limited_iff_mk] at *
  exact (le_min hx hy).trans (min_le_mk_add ..)

protected theorem Limited.sub (hx : Limited x) (hy : Limited y) : Limited (x - y) := by
  rw [sub_eq_add_neg]
  exact hx.add hy.neg

protected theorem Limited.of_abs_le (hy : Limited y) (h : |x| ≤ y) : Limited x := by
  obtain ⟨n, hn⟩ := hy
  exact ⟨n, h.trans ((le_abs_self y).trans hn)⟩

protected theorem Limited.of_le (hy : Limited y) (hx : 0 ≤ x) (h : x ≤ y) : Limited x :=
  hy.of_abs_le ((abs_of_nonneg hx).trans_le h)

protected theorem Limited.between (hx : Limited x) (hz : Limited z) (hl : x ≤ y) (hu : y ≤ z) :
    Limited y := by
  rcases le_total 0 y with h | h
  · exact hz.of_le h hu
  · exact hx.neg.of_abs_le ((abs_of_nonpos h).trans_le (neg_le_neg hl))

protected theorem Limited.min (hx : Limited x) (hy : Limited y) : Limited (min x y) := by
  rcases le_total x y with h | h
  · rwa [min_eq_left h]
  · rwa [min_eq_right h]

protected theorem Limited.max (hx : Limited x) (hy : Limited y) : Limited (max x y) := by
  rcases le_total x y with h | h
  · rwa [max_eq_right h]
  · rwa [max_eq_left h]

protected theorem Limited.sum {ι : Type*} {s : Finset ι} {f : ι → ★ ℝ}
    (h : ∀ i ∈ s, Limited (f i)) : Limited (∑ i ∈ s, f i) :=
  Finset.sum_induction _ Limited (fun _ _ => Limited.add) Limited.zero h

@[simp] theorem tiny_abs : Tiny |x| ↔ Tiny x := by
  simp only [tiny_iff_mk, mk_abs]

protected theorem Tiny.abs (hx : Tiny x) : Tiny |x| :=
  tiny_abs.mpr hx

@[simp] theorem tiny_neg : Tiny (-x) ↔ Tiny x := by
  simp only [tiny_iff_mk, mk_neg]

protected theorem Tiny.neg (hx : Tiny x) : Tiny (-x) :=
  tiny_neg.mpr hx

@[simp] protected theorem Tiny.zero : Tiny 0 := by
  simp [tiny_iff_mk]

protected theorem Tiny.add (hx : Tiny x) (hy : Tiny y) : Tiny (x + y) := by
  rw [tiny_iff_mk] at *
  exact (lt_min hx hy).trans_le (min_le_mk_add ..)

protected theorem Tiny.sub (hx : Tiny x) (hy : Tiny y) : Tiny (x - y) := by
  rw [sub_eq_add_neg]
  exact hx.add hy.neg

protected theorem Tiny.of_abs_le (hy : Tiny y) (h : |x| ≤ y) : Tiny x := by
  exact fun q hq => (h.trans (le_abs_self y)).trans_lt (hy q hq)

protected theorem Tiny.of_le (hy : Tiny y) (hx : 0 ≤ x) (h : x ≤ y) : Tiny x :=
  hy.of_abs_le ((abs_of_nonneg hx).trans_le h)

protected theorem Tiny.between (hx : Tiny x) (hz : Tiny z) (hl : x ≤ y) (hu : y ≤ z) :
    Tiny y := by
  rcases le_total 0 y with h | h
  · exact hz.of_le h hu
  · exact hx.neg.of_abs_le ((abs_of_nonpos h).trans_le (neg_le_neg hl))

protected theorem Tiny.min (hx : Tiny x) (hy : Tiny y) : Tiny (min x y) := by
  rcases le_total x y with h | h
  · rwa [min_eq_left h]
  · rwa [min_eq_right h]

protected theorem Tiny.max (hx : Tiny x) (hy : Tiny y) : Tiny (max x y) := by
  rcases le_total x y with h | h
  · rwa [max_eq_right h]
  · rwa [max_eq_left h]

protected theorem Tiny.sum {ι : Type*} {s : Finset ι} {f : ι → ★ ℝ}
    (h : ∀ i ∈ s, Tiny (f i)) : Tiny (∑ i ∈ s, f i) :=
  Finset.sum_induction _ Tiny (fun _ _ => Tiny.add) Tiny.zero h

@[simp] protected theorem Limited.one : Limited 1 := by
  simp [limited_iff_mk]

@[simp] protected theorem Limited.natCast (n : ℕ) : Limited n :=
  limited_iff_mk.mpr (mk_natCast_nonneg n)

@[simp] protected theorem Limited.intCast (n : ℤ) : Limited n :=
  limited_iff_mk.mpr (mk_intCast_nonneg n)

@[simp] protected theorem Limited.ratCast (q : ℚ) : Limited q :=
  limited_iff_mk.mpr (mk_ratCast_nonneg q)

@[simp] protected theorem Limited.ofNat (n : ℕ) [n.AtLeastTwo] : Limited (ofNat(n)) :=
  Limited.natCast n

theorem Limited.map_real (f : ℝ →+*o ★ ℝ) (x : ℝ) : Limited (f x) :=
  limited_iff_mk.mpr (mk_map_nonneg_of_archimedean f x)

protected theorem Limited.mul (hx : Limited x) (hy : Limited y) : Limited (x * y) := by
  rw [limited_iff_mk] at *
  rw [mk_mul]
  exact add_nonneg hx hy

protected theorem Limited.pow (hx : Limited x) (n : ℕ) : Limited (x ^ n) := by
  rw [limited_iff_mk] at *
  rw [mk_pow]
  exact nsmul_nonneg hx _

protected theorem Limited.prod {ι : Type*} {s : Finset ι} {f : ι → ★ ℝ}
    (h : ∀ i ∈ s, Limited (f i)) : Limited (∏ i ∈ s, f i) :=
  Finset.prod_induction _ Limited (fun _ _ => Limited.mul) Limited.one h

theorem Limited.exists_nat_gt (hx : Limited x) : ∃ n : ℕ, x < n :=
  exists_nat_gt_of_mk_nonneg (limited_iff_mk.mp hx)

theorem Tiny.limited (hx : Tiny x) : Limited x :=
  limited_iff_mk.mpr (tiny_iff_mk.mp hx).le

theorem Tiny.mul_limited (hx : Tiny x) (hy : Limited y) : Tiny (x * y) := by
  rw [tiny_iff_mk, mk_mul]
  exact (tiny_iff_mk.mp hx).trans_le (le_add_of_nonneg_right (limited_iff_mk.mp hy))

theorem Limited.mul_tiny (hx : Limited x) (hy : Tiny y) : Tiny (x * y) :=
  mul_comm y x ▸ hy.mul_limited hx

protected theorem Tiny.mul (hx : Tiny x) (hy : Tiny y) : Tiny (x * y) :=
  hx.mul_limited hy.limited

protected theorem Tiny.pow (hx : Tiny x) {n : ℕ} (hn : n ≠ 0) : Tiny (x ^ n) := by
  obtain ⟨n, rfl⟩ := Nat.exists_eq_succ_of_ne_zero hn
  rw [pow_succ]
  exact (hx.limited.pow _).mul_tiny hx

theorem limited_inv (hx : ¬ Tiny x) : Limited (x⁻¹) := by
  by_contra! h
  rw [tiny_iff_mk] at hx
  rw [limited_iff_mk] at h
  have h1 := (add_le_of_nonpos_left (not_lt.mp hx)).trans_lt (not_le.mp h)
  rw [← mk_mul] at h1
  have hx0 : x ≠ 0 := by
    rintro rfl; simp at h
  simp [hx0] at h1

protected theorem Limited.div (hx : Limited x) (hy : ¬ Tiny y) : Limited (x / y) := by
  rw [div_eq_mul_inv]
  exact hx.mul (limited_inv hy)

protected theorem Tiny.div (hx : Tiny x) (hy : ¬ Tiny y) : Tiny (x / y) := by
  rw [div_eq_mul_inv]
  exact hx.mul_limited (limited_inv hy)

theorem tiny_inv (hx : ¬ Limited x) : Tiny x⁻¹ := by
  by_contra! h
  exact hx (by simpa using limited_inv h)

theorem Tiny.abs_lt_one (hx : Tiny x) : |x| < 1 := by
  simpa using hx _ (show (0:ℚ) < 1 from zero_lt_one)

@[simp] theorem not_tiny_one : ¬ Tiny 1 :=
  fun h => (not_lt_of_ge (le_abs_self _)) h.abs_lt_one

theorem Tiny.lt_of_not_tiny (hx : Tiny x) (hy : ¬ Tiny y) (h : 0 ≤ y) : x < y :=
  lt_of_not_ge fun h' => hy (hx.of_le h h')

@[simp] theorem huge_abs : Huge |x| ↔ ¬ Limited x := by
  simp [Huge, Limited]

theorem not_huge_iff : ¬ Huge x ↔ ∃ n : ℕ, x ≤ n := by
  simp [Huge]

protected theorem Huge.pos (hx : Huge x) : 0 < x := by
  simpa using hx 0

protected theorem Huge.nonneg (hx : Huge x) : 0 ≤ x := hx.pos.le

protected theorem Huge.ne_zero (hx : Huge x) : x ≠ 0 := hx.pos.ne'

protected theorem Huge.one_lt (hx : Huge x) : 1 < x := by
  simpa using hx 1

protected theorem Huge.one_le (hx : Huge x) : 1 ≤ x := hx.one_lt.le

protected theorem Huge.of_le (hx : Huge x) (h : x ≤ y) : Huge y :=
  fun n => (hx n).trans_le h

theorem Huge.not_limited (hx : Huge x) : ¬ Limited x :=
  huge_abs.mp (hx.of_le (le_abs_self _))

theorem Limited.not_huge (hx : Limited x) : ¬ Huge x :=
  fun h => h.not_limited hx

theorem Huge.not_tiny (hx : Huge x) : ¬ Tiny x :=
  fun h => hx.not_limited h.limited

protected theorem Limited.lt (hx : Limited x) (hy : Huge y) : x < y :=
  lt_of_not_ge fun h => hx.not_huge (hy.of_le h)

theorem huge_iff (h : 0 ≤ x) : Huge x ↔ ¬ Limited x := by
  rw [← huge_abs, abs_of_nonneg h]

theorem limited_iff (h : 0 ≤ x) : Limited x ↔ ¬ Huge x := by
  rw [huge_iff h, not_not]

theorem Huge.add_limited (hx : Huge x) (hy : Limited y) : Huge (x + y) :=
  fun n => sub_lt_iff_lt_add.mp (((Limited.natCast n).sub hy).lt hx)

theorem Huge.sub_limited (hx : Huge x) (hy : Limited y) : Huge (x - y) := by
  rw [sub_eq_add_neg]
  exact hx.add_limited hy.neg

protected theorem Huge.add (hx : Huge x) (hy : Huge y) : Huge (x + y) :=
  hx.of_le (le_add_of_nonneg_right hy.nonneg)

theorem Huge.mul_not_tiny (hx : Huge x) (hy : ¬ Tiny y) (h : 0 ≤ y) : Huge (x * y) := by
  rw [huge_iff (mul_nonneg hx.nonneg h)]
  have hy0 := (Tiny.zero.lt_of_not_tiny hy h).ne'
  exact fun he => hx.not_limited (by simpa [hy0] using he.div hy)

protected theorem Huge.mul (hx : Huge x) (hy : Huge y) : Huge (x * y) :=
  hx.mul_not_tiny hy.not_tiny hy.nonneg

protected theorem Huge.inv (hx : Huge x) : Tiny x⁻¹ :=
  tiny_inv hx.not_limited

protected theorem Tiny.inv (hx : Tiny x) (h : 0 < x) : Huge x⁻¹ := by
  rw [huge_iff (inv_nonneg.mpr h.le)]
  exact fun he => not_tiny_one (by simpa [h.ne'] using hx.mul_limited he)

theorem Limited.div_huge (hx : Limited x) (hy : Huge y) : Tiny (x / y) := by
  rw [div_eq_mul_inv]
  exact hx.mul_tiny hy.inv

theorem Huge.div_limited (hx : Huge x) (hy : Limited y) (h : 0 < y) : Huge (x / y) :=
  fun n => (lt_div_iff₀ h).mpr (((Limited.natCast n).mul hy).lt hx)

theorem exists_larger_nat {ι : Type*} [Countable ι] (a : ι → ★ ℕ) :
    ∃ x, ∀ i, a i < x := by
  let b : Set.range a → ★ ℕ := Subtype.val
  have := (Set.countable_range a).to_subtype
  have ⟨x,hx⟩ : ∃ x, ∀ i, b i < x := Arith.satUpperN b fun s =>
    ⟨s.sup b + 1, fun _ hi => (Finset.le_sup hi).trans_lt (lt_add_one _)⟩
  exact ⟨x, fun i => hx ⟨a i,i,rfl⟩⟩

section
variable {ι κ : Type*} [Countable ι] [Countable κ]

private theorem interpolate {a b : ι → ★ ℝ} (h : ∀ i j, a i < b j) :
    ∃ x, ∀ i, a i < x ∧ x < b i := by
  let f i := (a i, b i)
  let l : Set.range f → ★ ℝ := fun y => y.val.1
  have := (Set.countable_range f).to_subtype
  let u : Set.range f → ★ ℝ := fun y => y.val.2
  have hlu (i j) : l i < u j := by
    rcases i with ⟨-,i,rfl⟩
    rcases j with ⟨-,j,rfl⟩
    exact h i j
  have ⟨x,hx⟩ : ∃ x, ∀ i, l i < x ∧ x < u i := by
    apply Arith.satR l u
    intro s
    by_cases hs : s.Nonempty
    · obtain ⟨i,-,hi⟩ := Finset.exists_max_image s l hs
      obtain ⟨j,-,hj⟩ := Finset.exists_min_image s u hs
      obtain ⟨x,hx,hx'⟩ := exists_between (hlu i j)
      exact ⟨x, fun k hk => ⟨(hi k hk).trans_lt hx, hx'.trans_le (hj k hk)⟩⟩
    · exact ⟨0, fun k hk => (hs ⟨k,hk⟩).elim⟩
  exact ⟨x, fun i => hx ⟨f i,i,rfl⟩⟩

open RealAPI in
theorem exists_larger (a : ι → ★ ℝ) : ∃ x, ∀ i, a i < x := by
  obtain ⟨y,hy⟩ := interpolate (a := fun _ => 0) (b := fun i => sExp (-a i))
    (fun _ _ => exp_pos _)
  refine ⟨-sLog y, fun i => ?_⟩
  rw [lt_neg, ← exp_lt_exp, exp_log (hy i).1]
  exact (hy i).2

theorem exists_smaller (a : ι → ★ ℝ) : ∃ x, ∀ i, x < a i :=
  let ⟨y,hy⟩ := exists_larger fun i => -a i
  ⟨-y, fun i => neg_lt.mp (hy i)⟩

theorem interpolate_countable {a : ι → ★ ℝ} {b : κ → ★ ℝ} (h : ∀ i j, a i < b j) :
    ∃ x, (∀ i, a i < x) ∧ (∀ j, x < b j) := by
  rcases isEmpty_or_nonempty ι with hι | ⟨⟨i⟩⟩
  · obtain ⟨x,hx⟩ := exists_smaller b
    exact ⟨x, isEmptyElim, hx⟩
  rcases isEmpty_or_nonempty κ with hκ | ⟨⟨j⟩⟩
  · obtain ⟨x,hx⟩ := exists_larger a
    exact ⟨x, hx, isEmptyElim⟩
  obtain ⟨x,hx⟩ := interpolate (a := fun ij : ι × κ => a ij.1) (b := fun ij => b ij.2)
    (fun _ _ => h ..)
  exact ⟨x, fun i' => (hx (i',j)).1, fun j' => (hx (i,j')).2⟩

end

theorem exists_huge : ∃ x, Huge x :=
  exists_larger (fun n : ℕ => n)

end

end OAI.AlgebraicGeometry.ZilberPink.Nonstandard
