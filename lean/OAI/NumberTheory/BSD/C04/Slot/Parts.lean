module

public import OAI.NumberTheory.BSD.C04.Box

/- See also Mathlib's interval partitions. -/

@[expose] public noncomputable section
set_option autoImplicit false
open scoped Classical

namespace OAI.NumberTheory.BSD

namespace Band

variable {I J : Band} {s t : Finset Band} {a b c x : ℝ}

theorem hi_mem_Ioc (I : Band) : I.hi ∈ I.Ioc := ⟨I.lt, le_rfl⟩

theorem mem_shift_Ioc : x ∈ (I.shift a).Ioc ↔ x - a ∈ I.Ioc := by
  simp [Ioc, lt_sub_iff_add_lt]

theorem mem_shift_Ioo : x ∈ (I.shift a).Ioo ↔ x - a ∈ I.Ioo := by
  simp [Ioo, sub_lt_iff_lt_add, lt_sub_iff_add_lt]

theorem shift_injective (a : ℝ) : Function.Injective fun K : Band => K.shift a :=
  fun _ _ h => by simpa using congrArg (fun K : Band => K.shift (-a)) h

theorem Apart.ne (h : I.Apart J) : I ≠ J := fun e => not_apart_self (e ▸ h)

theorem Apart.not_le (h : I.Apart J) : ¬ I ≤ J :=
  fun he => not_apart_self (h.mono le_rfl he)

namespace Parts

theorem mem_iff (hs : Parts s a b) : x ∈ Set.Ioc a b ↔ ∃ K ∈ s, x ∈ K.Ioc := by
  simp only [← hs.cover, Set.mem_iUnion₂, exists_prop]

theorem mk' (hab : a ≤ b) (apart : (s : Set Band).Pairwise Apart)
    (bounds : ∀ K ∈ s, a ≤ K.lo ∧ K.hi ≤ b)
    (cover : ∀ x ∈ Set.Ioc a b, ∃ K ∈ s, x ∈ K.Ioc) :
    Parts s a b where
  le := hab
  apart := apart
  cover := by
    ext x
    simp only [Set.mem_iUnion₂, exists_prop]
    refine ⟨?_, cover x⟩
    rintro ⟨K, hK, hx⟩
    exact ⟨(bounds K hK).1.trans_lt hx.1, hx.2.trans (bounds K hK).2⟩

theorem eq_of_mem (hs : Parts s a b) (hI : I ∈ s) (hJ : J ∈ s)
    (hi : x ∈ I.Ioc) (hj : x ∈ J.Ioc) : I = J :=
  by_contra fun hn => Set.disjoint_left.mp (disjoint_Ioc.mpr (hs.apart hI hJ hn)) hi hj

theorem nonempty_iff (hs : Parts s a b) : s.Nonempty ↔ a < b := by
  constructor
  · rintro ⟨K, hK⟩
    exact ((hs.bounds hK).1.trans_lt K.lt).trans_le (hs.bounds hK).2
  · intro hab
    obtain ⟨K, hK, _⟩ := hs.mem_iff.mp (show b ∈ Set.Ioc a b from ⟨hab, le_rfl⟩)
    exact ⟨K, hK⟩

theorem nonempty (hs : Parts s I.lo I.hi) : s.Nonempty := hs.nonempty_iff.mpr I.lt

theorem empty (a : ℝ) : Parts ∅ a a := ⟨le_rfl, by simp, by simp⟩

theorem singleton (I : Band) : Parts {I} I.lo I.hi :=
  ⟨I.lt.le, by simp, by simp [Ioc]⟩

theorem shift (hs : Parts s a b) (x : ℝ) :
    Parts (s.image fun K => K.shift x) (a+x) (b+x) where
  le := by simpa using hs.le
  apart := by
    intro K hK' J hJ' hn
    obtain ⟨K, hK, rfl⟩ := Finset.mem_image.mp hK'
    obtain ⟨J, hJ, rfl⟩ := Finset.mem_image.mp hJ'
    exact (shift_apart_shift x).mpr (hs.apart hK hJ (ne_of_apply_ne (Band.shift · x) hn))
  cover := by
    ext y
    rw [Set.mem_iUnion₂]
    simpa [mem_shift_Ioc, Set.mem_Ioc, lt_sub_iff_add_lt, sub_le_iff_le_add] using
      (hs.mem_iff (x := y - x)).symm

theorem disjoint (hs : Parts s a b) (ht : Parts t b c) : Disjoint s t :=
  Finset.disjoint_left.mpr fun ⦃I⦄ hsI htI =>
    I.lt.not_ge ((hs.bounds hsI).2.trans (ht.bounds htI).1)

theorem union (hs : Parts s a b) (ht : Parts t b c) : Parts (s ∪ t) a c where
  le := hs.le.trans ht.le
  apart := by
    intro I hI J hJ hn
    rcases Finset.mem_union.mp hI with hi | hi <;> rcases Finset.mem_union.mp hJ with hj | hj
    · exact hs.apart hi hj hn
    · exact .inl ((hs.bounds hi).2.trans (ht.bounds hj).1)
    · exact .inr ((hs.bounds hj).2.trans (ht.bounds hi).1)
    · exact ht.apart hi hj hn
  cover := by
    ext x
    rw [Set.mem_iUnion₂, ← Set.Ioc_union_Ioc_eq_Ioc hs.le ht.le, Set.mem_union, hs.mem_iff, ht.mem_iff]
    simp only [exists_prop, Finset.mem_union, or_and_right, exists_or]

theorem snoc (hs : Parts s a I.lo) : Parts (insert I s) a I.hi := by
  simpa using hs.union (singleton I)

theorem snoc_notMem (hs : Parts s a I.lo) : I ∉ s :=
  fun hi => I.lt.not_ge (hs.bounds hi).2

theorem erase_last (hs : Parts s a I.hi) (hi : I ∈ s) : Parts (s.erase I) a I.lo := by
  refine mk' (hs.bounds hi).1 (hs.apart.mono (Finset.coe_subset.mpr (Finset.erase_subset ..))) ?_ ?_
  · intro K hK
    obtain ⟨hn, hK⟩ := Finset.mem_erase.mp hK
    refine ⟨(hs.bounds hK).1, ?_⟩
    exact (hs.apart hK hi hn).resolve_right (K.lt.trans_le (hs.bounds hK).2).not_ge
  · intro x hx
    obtain ⟨K, hK, hxK⟩ := hs.mem_iff.mp (show x ∈ Set.Ioc a I.hi from
      ⟨hx.1, hx.2.trans I.lt.le⟩)
    have hn : K ≠ I := by rintro rfl; exact hxK.1.not_ge hx.2
    exact ⟨K, Finset.mem_erase.mpr ⟨hn, hK⟩, hxK⟩

/-- Induct along a partition, appending a band at the right. -/
@[elab_as_elim]
theorem induction {motive : ∀ (s : Finset Band) (b : ℝ), Parts s a b → Prop} (hs : Parts s a b)
    (empty : motive ∅ a (.empty a))
    (snoc : ∀ (I : Band) (t : Finset Band) (ht : Parts t a I.lo),
      motive t I.lo ht → motive (insert I t) I.hi ht.snoc) :
    motive s b hs := by
  induction s using Finset.strongInductionOn generalizing b with
  | _ s ih =>
    rcases hs.le.eq_or_lt with rfl | hlt
    · have he : s = ∅ := Finset.not_nonempty_iff_eq_empty.mp (by simp [hs.nonempty_iff])
      subst s
      exact empty
    · obtain ⟨I, hi, hbi⟩ := hs.mem_iff.mp (show b ∈ Set.Ioc a b from ⟨hlt, le_rfl⟩)
      have hb : b = I.hi := hbi.2.antisymm (hs.bounds hi).2
      subst b
      obtain ⟨t, ht⟩ : ∃ t, t = s.erase I := ⟨_, rfl⟩
      have hu : Parts t a I.lo := ht.symm ▸ hs.erase_last hi
      have hsub : t ⊂ s := ht.symm ▸ Finset.erase_ssubset hi
      have he : s = insert I t := by rw [ht, Finset.insert_erase hi]
      clear ht
      subst s
      exact snoc I t hu (ih t hsub hu)

theorem sum_sub (hs : Parts s a b) {G : Type*} [AddCommGroup G] (f : ℝ → G) :
    ∑ I ∈ s, (f I.hi - f I.lo) = f b - f a := by
  induction hs using induction with
  | empty => simp
  | snoc I t ht ih => rw [Finset.sum_insert ht.snoc_notMem, ih]; abel

theorem sum_ell (hs : Parts s a b) : ∑ I ∈ s, I.ell = b - a := hs.sum_sub id

theorem sum_upper_sub_lower (hs : Parts s a b) :
    ∑ I ∈ s, (I.upper - I.lower) = Real.exp b - Real.exp a := hs.sum_sub Real.exp

theorem sum_m (hs : Parts s a b) {h : ℝ} (hh : 0 < h) :
    ∑ I ∈ s, (Box.mk I h hh).m = h * (b-a) := by simp [Box.m, ← Finset.mul_sum, hs.sum_ell]

theorem sum_M (hs : Parts s a b) {h : ℝ} (hh : 0 < h) :
    ∑ I ∈ s, (Box.mk I h hh).M = h * (Real.exp b - Real.exp a) := by
  simp [Box.M, ← Finset.mul_sum, hs.sum_upper_sub_lower]

theorem biUnion (hs : Parts s a b) (p : Band → Finset Band)
    (hp : ∀ I ∈ s, Parts (p I) I.lo I.hi) :
    Parts (s.biUnion p) a b := by
  induction hs using induction with
  | empty => simpa using empty a
  | snoc I t ht ih =>
    rw [Finset.biUnion_insert, Finset.union_comm]
    exact (ih fun J hj => hp J (Finset.mem_insert_of_mem hj)).union (hp I (Finset.mem_insert_self ..))

theorem biUnion_pairwiseDisjoint (hs : Parts s a b) (p : Band → Finset Band)
    (hp : ∀ I ∈ s, Parts (p I) I.lo I.hi) :
    (s : Set Band).PairwiseDisjoint p :=
  fun I hi J hj hn => Finset.disjoint_left.mpr fun _ hki hkj =>
    not_apart_self ((hs.apart hi hj hn).mono ((hp I hi).sub hki) ((hp J hj).sub hkj))

end Parts

section Cell

variable (a : ℝ) {d : ℝ} (hd : 0 < d) (hd' : d ≤ 0.54)

/-- Uniform mesh cell, numbering from zero. -/
def cell (a : ℝ) {d : ℝ} (hd : 0 < d) (hd' : d ≤ 0.54) (n : ℕ) : Band where
  lo := a + n * d
  hi := a + (n+1:ℕ) * d
  lt := by push_cast; linarith
  short := by push_cast; linarith

@[simp] theorem cell_lo (n : ℕ) : (cell a hd hd' n).lo = a + n * d := rfl
@[simp] theorem cell_hi (n : ℕ) : (cell a hd hd' n).hi = a + ((n+1:ℕ):ℝ) * d := rfl
@[simp] theorem cell_ell (n : ℕ) : (cell a hd hd' n).ell = d := by simp [ell]; ring

theorem cell_injective : Function.Injective (cell a hd hd') := by
  intro m n he
  have h := congrArg lo he
  simpa [mul_left_inj' hd.ne'] using h

theorem parts_cell (n : ℕ) : Parts ((Finset.range n).image (cell a hd hd')) a (a + n*d) := by
  induction n with
  | zero => simpa using Parts.empty a
  | succ n ih =>
    rw [Finset.range_add_one, Finset.image_insert]
    exact Parts.snoc (I := cell a hd hd' n) ih

end Cell

variable {δ : ℝ}

theorem exists_parts_uniform (hab : a < b) {n : ℕ} (hn : 0 < n)
    (hd : (b-a)/n ≤ 0.54) :
    ∃ s : Finset Band, Parts s a b ∧ s.card = n ∧ ∀ I ∈ s, I.ell = (b-a)/n := by
  have hn' : 0 < (n : ℝ) := by exact_mod_cast hn
  have hpos := div_pos (sub_pos.mpr hab) hn'
  have h := parts_cell a hpos hd n
  rw [mul_div_cancel₀ _ hn'.ne', add_sub_cancel] at h
  refine ⟨_, h, ?_, ?_⟩
  · rw [Finset.card_image_of_injective _ (cell_injective ..), Finset.card_range]
  · intro I hi
    obtain ⟨k, -, rfl⟩ := Finset.mem_image.mp hi
    exact cell_ell ..

theorem exists_parts_regular (hd : 0 < δ) (hle : δ ≤ 0.54) (hab : δ ≤ b-a) :
    ∃ s, Parts s a b ∧ ∀ I ∈ s, δ/2 ≤ I.ell ∧ I.ell ≤ δ := by
  let n : ℕ := ⌈(b-a)/δ⌉₊
  have hpos := hd.trans_le hab
  have he : (b-a)/δ ≤ n := Nat.le_ceil _
  have hn : 0 < (n : ℝ) := (div_pos hpos hd).trans_le he
  have hle' : (b-a)/n ≤ δ := (div_le_iff₀' hn).mpr ((div_le_iff₀ hd).mp he)
  obtain ⟨s, hs, -, hell⟩ := exists_parts_uniform (sub_pos.mp hpos) (by exact_mod_cast hn)
    (hle'.trans hle)
  refine ⟨s, hs, fun I hi => ?_⟩
  rw [hell I hi]
  refine ⟨(le_div_iff₀ hn).mpr ?_, hle'⟩
  have h : (n : ℝ) < (b-a)/δ + 1 := Nat.ceil_lt_add_one (div_pos hpos hd).le
  rw [← sub_lt_iff_lt_add, lt_div_iff₀ hd] at h
  linarith

theorem exists_parts_small (hab : a ≤ b) (hd : 0 < δ) :
    ∃ s, Parts s a b ∧ ∀ I ∈ s, I.ell ≤ δ := by
  rcases hab.eq_or_lt with rfl | hlt
  · exact ⟨_, .empty _, by simp⟩
  let d := min (min δ (b-a)) 0.54
  have hd' : 0 < d := lt_min (lt_min hd (sub_pos.mpr hlt)) (by norm_num)
  obtain ⟨s, hs, h⟩ := exists_parts_regular hd' (min_le_right ..)
    (a := a) (b := b) ((min_le_left ..).trans (min_le_right ..))
  exact ⟨s, hs, fun I hi => (h I hi).2.trans ((min_le_left ..).trans (min_le_left ..))⟩

theorem exists_parts (hab : a ≤ b) : ∃ s, Parts s a b :=
  let ⟨s, hs, _⟩ := exists_parts_small hab zero_lt_one
  ⟨s, hs⟩

theorem upper_sub_lower_le (I : Band) : I.upper - I.lower ≤ I.upper * I.ell := by
  rw [← I.avg_mul_ell]
  exact mul_le_mul_of_nonneg_right I.avg_le_upper I.ell_pos.le

theorem exists_parts_freq (hab : a ≤ b) (hd : 0 < δ) :
    ∃ s, Parts s a b ∧ ∀ I ∈ s, I.upper - I.lower ≤ δ := by
  obtain ⟨s, hs, h⟩ := exists_parts_small hab (div_pos hd (Real.exp_pos b))
  refine ⟨s, hs, fun I hi => I.upper_sub_lower_le.trans ?_⟩
  exact (mul_le_mul_of_nonneg_right (Real.exp_le_exp.mpr (hs.bounds hi).2)
    I.ell_pos.le).trans ((le_div_iff₀' (Real.exp_pos b)).mp (h I hi))

/-- Lower sums approximate the integral of `exp`. -/
theorem exists_parts_lower (hab : a ≤ b) (hd : 0 < δ) :
    ∃ s, Parts s a b ∧ Real.exp b - Real.exp a - δ < ∑ I ∈ s, I.lower * I.ell := by
  obtain ⟨ε, he, he'⟩ : ∃ ε : ℝ, 0 < ε ∧ ε*(b-a) < δ := by
    have hp : 0 < b-a+1 := by linarith
    refine ⟨_, div_pos hd hp, ?_⟩
    linarith [div_mul_cancel₀ δ hp.ne', div_pos hd hp]
  obtain ⟨s, hs, h⟩ := exists_parts_freq hab he
  refine ⟨s, hs, sub_lt_iff_lt_add.mpr ?_⟩
  refine lt_of_le_of_lt ?_ (add_lt_add_right he' (∑ I ∈ s, I.lower * I.ell))
  rw [← hs.sum_upper_sub_lower, ← hs.sum_ell, Finset.mul_sum, ← Finset.sum_add_distrib]
  refine Finset.sum_le_sum fun I hi => I.upper_sub_lower_le.trans ?_
  rw [← add_mul]
  exact mul_le_mul_of_nonneg_right (by linarith [h I hi]) I.ell_pos.le

theorem Parts.extend (hs : Parts s a b) {a' b' : ℝ} (ha : a' ≤ a) (hb : b ≤ b') :
    ∃ t, Parts t a' b' ∧ s ⊆ t := by
  obtain ⟨t, ht⟩ := exists_parts ha
  obtain ⟨u, hu⟩ := exists_parts hb
  exact ⟨_, (ht.union hs).union hu, Finset.subset_union_right.trans Finset.subset_union_left⟩

theorem exists_parts_mem (ha : a ≤ I.lo) (hb : I.hi ≤ b) :
    ∃ s, Parts s a b ∧ I ∈ s := by
  simpa only [Finset.singleton_subset_iff] using (Parts.singleton I).extend ha hb

theorem exists_parts_extend (hab : a ≤ b)
    (apart : (s : Set Band).Pairwise Apart)
    (bounds : ∀ I ∈ s, a ≤ I.lo ∧ I.hi ≤ b) :
    ∃ t, Parts t a b ∧ s ⊆ t := by
  induction s using Finset.strongInductionOn generalizing b with
  | _ s ih =>
    rcases s.eq_empty_or_nonempty with rfl | hne
    · obtain ⟨t, ht⟩ := exists_parts hab
      exact ⟨t, ht, Finset.empty_subset _⟩
    obtain ⟨I, hi, hmax⟩ := s.exists_max_image Band.hi hne
    obtain ⟨hai, hib⟩ := bounds I hi
    have bd (J) (hj : J ∈ s.erase I) : a ≤ J.lo ∧ J.hi ≤ I.lo := by
      rw [Finset.mem_erase] at hj
      exact ⟨(bounds J hj.2).1,
        (apart hj.2 hi hj.1).resolve_right (J.lt.trans_le (hmax J hj.2)).not_ge⟩
    obtain ⟨t, ht, hsub⟩ := ih _ (Finset.erase_ssubset hi) hai
      (apart.mono (Finset.coe_subset.mpr (Finset.erase_subset ..))) bd
    obtain ⟨u, hu, hsub'⟩ := ht.snoc.extend le_rfl hib
    exact ⟨u, hu, (by rw [← Finset.insert_erase hi]
                      exact (Finset.insert_subset_insert I hsub).trans hsub')⟩

/-- Make all interior points from a finite set into partition endpoints. -/
theorem exists_parts_avoid (hab : a ≤ b) (e : Finset ℝ) (hd : 0 < δ) :
    ∃ s, Parts s a b ∧ (∀ I ∈ s, I.ell ≤ δ) ∧ (∀ I ∈ s, ∀ x ∈ e, x ∉ I.Ioo) := by
  induction e using Finset.induction_on generalizing a b with
  | empty =>
    obtain ⟨s, hs, h⟩ := exists_parts_small hab hd
    exact ⟨s, hs, h, by simp⟩
  | @insert x e _ ih =>
    by_cases hx : x ∈ Set.Ioo a b
    · obtain ⟨s, hs, ms, es⟩ := ih hx.1.le
      obtain ⟨t, ht, mt, et⟩ := ih hx.2.le
      refine ⟨_, hs.union ht, ?_, ?_⟩
      · exact fun I hi => (Finset.mem_union.mp hi).elim (ms I) (mt I)
      intro I hi y hy
      rw [Finset.mem_union] at hi
      rcases Finset.mem_insert.mp hy with rfl | hy'
      · rintro ⟨hl, hr⟩
        rcases hi with h | h
        · exact hr.not_ge (hs.bounds h).2
        · exact hl.not_ge (ht.bounds h).1
      · exact hi.elim (fun h => es I h y hy') (fun h => et I h y hy')
    · obtain ⟨s, hs, ms, es⟩ := ih hab
      refine ⟨s, hs, ms, fun I hi y hy => ?_⟩
      rcases Finset.mem_insert.mp hy with rfl | hy'
      · exact fun h => hx ⟨(hs.bounds hi).1.trans_lt h.1, h.2.trans_le (hs.bounds hi).2⟩
      · exact es I hi y hy'

theorem sub_or_apart (hlo : I.lo ∉ J.Ioo) (hhi : I.hi ∉ J.Ioo) :
    J ≤ I ∨ J.Apart I := by
  refine or_iff_not_imp_right.mpr fun hn => ?_
  rw [Apart, not_or, not_le, not_le] at hn
  exact ⟨le_of_not_gt fun h => hlo ⟨h, hn.1⟩, le_of_not_gt fun h => hhi ⟨hn.2, h⟩⟩

theorem Parts.inside (hs : Parts s a b) (ha : a ≤ I.lo) (hb : I.hi ≤ b)
    (h : ∀ J ∈ s, J ≤ I ∨ J.Apart I) :
    Parts (s.filter (· ≤ I)) I.lo I.hi := by
  refine .mk' I.lt.le (hs.apart.mono (Finset.coe_subset.mpr (Finset.filter_subset ..)))
    (fun _ hj => (Finset.mem_filter.mp hj).2) ?_
  intro x hx
  obtain ⟨J, hj, hxj⟩ := hs.mem_iff.mp (show x ∈ Set.Ioc a b from
    ⟨ha.trans_lt hx.1, hx.2.trans hb⟩)
  refine ⟨J, Finset.mem_filter.mpr ⟨hj, (h J hj).resolve_right ?_⟩, hxj⟩
  exact fun ha => Set.disjoint_left.mp (disjoint_Ioc.mpr ha) hxj hx

theorem exists_parts_respecting (hab : a ≤ b) (u : Finset Band) (hd : 0 < δ) :
    ∃ s, Parts s a b ∧ (∀ J ∈ s, J.ell ≤ δ) ∧ (∀ I ∈ u, ∀ J ∈ s, J ≤ I ∨ J.Apart I) := by
  obtain ⟨s, hs, ms, es⟩ := exists_parts_avoid hab (u.image lo ∪ u.image hi) hd
  exact ⟨s, hs, ms, fun I hi J hj =>
    sub_or_apart (es J hj _ (Finset.mem_union_left _ (Finset.mem_image_of_mem _ hi)))
      (es J hj _ (Finset.mem_union_right _ (Finset.mem_image_of_mem _ hi)))⟩

theorem exists_window (u : Finset Band) :
    ∃ a b, a ≤ b ∧ ∀ I ∈ u, a ≤ I.lo ∧ I.hi ≤ b := by
  obtain ⟨a, ha⟩ := (u.image lo).bddBelow
  obtain ⟨b, hb⟩ := (u.image hi).bddAbove
  exact ⟨a, max a b, le_max_left .., fun I hi =>
    ⟨ha (Finset.mem_image_of_mem _ hi),
     (hb (Finset.mem_image_of_mem _ hi)).trans (le_max_right ..)⟩⟩

/-- A common grid for a finite list of bands. -/
theorem exists_common_grid (u : Finset Band) :
    ∃ s : Finset Band, (s : Set Band).Pairwise Apart ∧
      (∀ I ∈ u, ∀ J ∈ s, J ≤ I ∨ J.Apart I) ∧
      (∀ I ∈ u, Parts (s.filter (· ≤ I)) I.lo I.hi) := by
  obtain ⟨a, b, hab, bd⟩ := exists_window u
  obtain ⟨s, hs, -, es⟩ := exists_parts_respecting hab u zero_lt_one
  exact ⟨s, hs.apart, es, fun I hi => hs.inside (bd I hi).1 (bd I hi).2 (es I hi)⟩

/-- Each band of `s` is contained in a band of `t`. -/
def Refines (s t : Finset Band) : Prop := ∀ J ∈ s, ∃ I ∈ t, J ≤ I

theorem Refines.refl (s : Finset Band) : Refines s s := fun I hi => ⟨I, hi, le_rfl⟩

theorem Refines.trans {u : Finset Band} (h : Refines s t) (k : Refines t u) : Refines s u := by
  intro J hj
  obtain ⟨I, hi, hji⟩ := h J hj
  obtain ⟨K, hk, hik⟩ := k I hi
  exact ⟨K, hk, hji.trans hik⟩

theorem Refines.sub_or_apart (h : Refines s t) (ht : Parts t a b)
    (hi : I ∈ t) (hj : J ∈ s) : J ≤ I ∨ J.Apart I := by
  obtain ⟨K, hk, hjk⟩ := h J hj
  rcases eq_or_ne K I with rfl | hn
  · exact .inl hjk
  · exact .inr ((ht.apart hk hi hn).mono hjk le_rfl)

theorem Refines.parts (h : Refines s t) (hs : Parts s a b) (ht : Parts t a b) (hi : I ∈ t) :
    Parts (s.filter (· ≤ I)) I.lo I.hi :=
  hs.inside (ht.bounds hi).1 (ht.bounds hi).2 fun _ hj => h.sub_or_apart ht hi hj

theorem Parts.refines (hs : Parts s a b) (ht : Parts t a b)
    (h : ∀ I ∈ t, ∀ J ∈ s, J ≤ I ∨ J.Apart I) : Refines s t := by
  intro J hj
  obtain ⟨I, hi, hx⟩ := ht.mem_iff.mp (hs.mem_iff.mpr ⟨J, hj, J.hi_mem_Ioc⟩)
  exact ⟨I, hi, (h I hi J hj).resolve_right fun ha =>
    Set.disjoint_left.mp (disjoint_Ioc.mpr ha) J.hi_mem_Ioc hx⟩

theorem Parts.common (hs : Parts s a b) (ht : Parts t a b) :
    ∃ u, Parts u a b ∧ Refines u s ∧ Refines u t := by
  obtain ⟨u, hu, -, h⟩ := exists_parts_respecting hs.le (s ∪ t) zero_lt_one
  exact ⟨u, hu, hu.refines hs (fun I hi => h I (Finset.mem_union_left _ hi)),
    hu.refines ht (fun I hi => h I (Finset.mem_union_right _ hi))⟩

theorem Refines.sum (h : Refines s t) (ht : Parts t a b) {M : Type*} [AddCommMonoid M]
    (f : Band → M) :
    ∑ J ∈ s, f J = ∑ I ∈ t, ∑ J ∈ s.filter (· ≤ I), f J := by
  have hu : t.biUnion (fun I => s.filter (· ≤ I)) = s := by
    ext J
    rw [Finset.mem_biUnion]
    constructor
    · rintro ⟨_, -, hj⟩
      exact (Finset.mem_filter.mp hj).1
    · intro hj
      obtain ⟨I, hi, hji⟩ := h J hj
      exact ⟨I, hi, Finset.mem_filter.mpr ⟨hj, hji⟩⟩
  rw [← Finset.sum_biUnion, hu]
  exact fun I hi J hj hn => Finset.disjoint_left.mpr fun K hki hkj =>
    not_apart_self ((ht.apart hi hj hn).mono (Finset.mem_filter.mp hki).2 (Finset.mem_filter.mp hkj).2)

end Band

namespace Box

/-- Replace a box's band, preserving thickness. -/
def onBand (B : Box) (I : Band) : Box := ⟨I, B.h, B.pos⟩

@[simp] theorem onBand_band (B : Box) (I : Band) : (B.onBand I).band = I := rfl
@[simp] theorem onBand_h (B : Box) (I : Band) : (B.onBand I).h = B.h := rfl
@[simp] theorem onBand_self (B : Box) : B.onBand B.band = B := rfl
@[simp] theorem onBand_onBand (B : Box) (I J : Band) :
    (B.onBand I).onBand J = B.onBand J := rfl

variable {B : Box} {I J : Band}

@[simp] theorem onBand_le : B.onBand I ≤ B ↔ I ≤ B.band := by simp [le_def]

@[simp] theorem onBand_le_onBand : B.onBand I ≤ B.onBand J ↔ I ≤ J := by simp [le_def]

theorem onBand_injective (B : Box) : Function.Injective B.onBand :=
  fun _ _ h => congrArg band h

theorem Apart.ne {B C : Box} (h : B.Apart C) : B ≠ C := fun e => not_apart_self (e ▸ h)

theorem exists_apart (s : Finset Box) {r : ℝ} (hr : 0 < r) :
    ∃ B : Box, B.m = r ∧ ∀ C ∈ s, B.Apart C := by
  obtain ⟨_, b, _, bd⟩ := Band.exists_window (s.image band)
  let I : Band := ⟨b, b + 0.54, by linarith, by linarith⟩
  exact ⟨⟨I, r / I.ell, div_pos hr I.ell_pos⟩, div_mul_cancel₀ r I.ell_pos.ne',
    fun C hC => .inr (bd C.band (Finset.mem_image_of_mem _ hC)).2⟩

end Box

namespace Band.Parts

variable {s : Finset Band} {B : Box}

theorem onBand_le (hs : Parts s B.band.lo B.band.hi) {I : Band} (hi : I ∈ s) :
    B.onBand I ≤ B := Box.onBand_le.mpr (hs.sub hi)

theorem sum_onBand_m (hs : Parts s B.band.lo B.band.hi) : ∑ I ∈ s, (B.onBand I).m = B.m :=
  hs.sum_m B.pos

theorem sum_onBand_M (hs : Parts s B.band.lo B.band.hi) : ∑ I ∈ s, (B.onBand I).M = B.M :=
  hs.sum_M B.pos

end Band.Parts

end OAI.NumberTheory.BSD
