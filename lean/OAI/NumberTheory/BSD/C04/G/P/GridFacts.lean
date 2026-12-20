module
public import OAI.NumberTheory.BSD.C04.G.P.GridSums
public import OAI.NumberTheory.BSD.C04.G.I.RoundFacts

/-!
# Physical grid facts

Correctness of partition choices, bounds on masses and scores.
Imports GridSums for slicing identities. Open scoped `Round` for money.
-/

@[expose] public noncomputable section
namespace OAI.NumberTheory.BSD.C04.G.Round

variable {b : GRW} (r : Round b)

attribute [scoped money_unfold] radius H Moments

lemma radius_pos : 0 < r.radius := by money

lemma H_pos (j i) : 0 < r.H j i := by money

lemma age_spec (i) : r.AgeSpec i (r.age i) := by
  apply Classical.epsilon_spec
  obtain ⟨p, first, last, mesh, marks⟩ := Partition.exists_fine
    r.radius_pos.le (Real.exp_pos (-(r.T:ℝ)^3)) _ <|
    (Set.finite_range (fun j ↦ r.H j i)).union (Set.finite_range (fun j ↦ r.eps * r.H j i))
  refine ⟨p, first, last, ?_, ?_, mesh⟩
  · exact fun j ↦ marks _ (.inl ⟨j,rfl⟩) (by money) (by money)
  · exact fun j ↦ marks _ (.inr ⟨j,rfl⟩) (by money) (by money)

lemma col_spec : r.ColSpec (r.col 0) := by
  rw [col, ite_eq_left rfl]
  apply Classical.epsilon_spec
  let a := (⋃ bin, insert (r.start bin 0) (insert (r.start bin 1)
    (Set.range (r.offset bin))))
  have ha : a.Finite := Set.finite_iUnion fun _ ↦ ((Set.finite_range _).insert _).insert _
  let s := insert (-1) (insert 1 (insert (-r.eps) (insert r.eps (a ∪ (· + 1) '' a))))
  have hs : s.Finite := ((((ha.union (ha.image _)).insert _).insert _).insert _).insert _
  obtain ⟨p, first, last, -, marks⟩ := Partition.exists_fine
    (show -r.radius ≤ r.radius by money) zero_lt_one _ <|
      (Set.finite_iUnion fun j ↦ hs.image (r.ell j * ·)).insert 0
  have mark j {x : ℝ} (hx : -1 ≤ x ∧ x ≤ 1) (h : x ∈ s) : p.mark (r.ell j * x) :=
    marks _ (.inr (Set.mem_iUnion.mpr ⟨j,x,h,rfl⟩)) (by money) (by money)
  have both j {x : ℝ} (hx : -1 + r.eps ≤ x ∧ x ≤ -r.eps) (h : x ∈ a) :
      p.mark (r.ell j * x) ∧ p.mark (r.ell j * (x+1)) := by
    constructor
    · exact mark j (by money) (.inr (.inr (.inr (.inr (.inl h)))))
    · exact mark j (by money) (.inr (.inr (.inr (.inr (.inr ⟨x,h,rfl⟩)))))

  have ba j bin g := both j (r.offset_bounds bin g)
    (Set.mem_iUnion.mpr ⟨bin, .inr (.inr ⟨g,rfl⟩)⟩)
  have st j bin {x : ℝ} (h : x = 0 ∨ x = 1) :=
    both j (r.start_bounds bin (u := x) (by rcases h with rfl|rfl <;> norm_num)
      (by rcases h with rfl|rfl <;> norm_num))
      (Set.mem_iUnion.mpr ⟨bin, by rcases h with rfl|rfl <;> simp⟩)
  refine ⟨p, first, last, marks _ (.inl rfl) (by money) (by money), ?_, ?_, ?_, ?_,
    fun j b g ↦ (ba j b g).1, fun j b g ↦ (ba j b g).2,
    fun j b _ h ↦ (st j b h).1, fun j b _ h ↦ (st j b h).2⟩
  · intro j; simpa using mark j (x := -1) (by money) (by simp [s])
  · intro j; simpa using mark j (x := 1) (by money) (by simp [s])
  · intro j
    rw [mul_comm, ← mul_neg]
    exact mark j (by money) (by simp [s])
  · intro j
    rw [mul_comm]
    exact mark j (by money) (by simp [s])

lemma col_unit {i} (h : i ≠ 0) : r.col i = .unit := ite_eq_right h

lemma col_unit_bounds {i} (h : i ≠ 0) :
    (r.col i).first = 0 ∧ (r.col i).last = 1 := by
  rw [r.col_unit h]
  exact ⟨Nat.cast_zero, Nat.cast_one⟩

lemma age_zero (i) : (r.age i).mark 0 := (r.age_spec i).first ▸ (r.age i).mark_first

lemma age_lo_nonneg (i a) : 0 ≤ (r.age i).lo a := by
  rw [← (r.age_spec i).first]
  exact (r.age i).first_le_lo a

lemma age_hi_pos (i a) : 0 < (r.age i).hi a :=
  (r.age_lo_nonneg ..).trans_lt ((r.age i).lo_lt_hi _)

lemma denom_bounds (i) : 1 ≤ r.denom i ∧ r.denom i ≤ (r.n:ℝ)^2 := by
  unfold denom
  split <;> money

attribute [scoped money_add denom] denom_bounds

lemma col_span_le (i) : (r.col i).last - (r.col i).first ≤ 1 := by
  by_cases h : i = 0
  · subst i
    rw [r.col_spec.first, r.col_spec.last]
    money
  · rw [(r.col_unit_bounds h).1, (r.col_unit_bounds h).2, sub_zero]

lemma col_len_le (i x) : (r.col i).len x ≤ 1 :=
  (sub_le_sub ((r.col i).hi_le_last _) ((r.col i).first_le_lo _)).trans (r.col_span_le i)

lemma mass_le (i c) : r.mass i c ≤ Real.exp (-(r.T:ℝ)^3) := by
  have := r.col_len_le i c.col
  have := (r.age_spec i).length c.age
  unfold mass
  money [(r.age i).len_pos c.age]

attribute [scoped money_add mass] mass_pos mass_le
attribute [scoped money_add vol] vol_pos
attribute [scoped money_add restVol] restVol_pos

lemma sum_rect (i l u h) (f : r.Cell i → ℝ) :
    ∑ c ∈ r.rect i l u h, f c =
      ∑ x ∈ (r.col i).cells l u, ∑ a ∈ (r.age i).cells 0 h, f ⟨x,a⟩ := by
  rw [← Finset.sum_product']
  refine Finset.sum_equiv (r.cellEquiv i) ?_ (fun _ _ ↦ rfl)
  intro c
  rw [mem_rect, Finset.mem_product]
  change _ ↔ _ ∧ c.age ∈ _
  rw [(r.age i).mem_cells, and_iff_right (r.age_lo_nonneg i c.age)]
  rfl

lemma sum_mass_rect (i) {l u h}
    (hl : (r.col i).mark l) (hu : (r.col i).mark u) (hh : (r.age i).mark h)
    (hle : l ≤ u) :
    ∑ c ∈ r.rect i l u h, r.mass i c = (u - l) * h / r.denom i := by
  have hh' : 0 ≤ h := by simpa only [(r.age_spec i).first] using hh.first_le
  rw [sum_rect]
  simp only [mass, div_eq_mul_inv, ← Finset.sum_mul, ← Finset.mul_sum]
  rw [(r.col i).sum_len_cells hl hu hle,
    (r.age i).sum_len_cells (r.age_zero i) hh hh', sub_zero]

lemma sum_mass (i) :
    ∑ c, r.mass i c = ((r.col i).last - (r.col i).first) * r.radius / r.denom i := by
  rw [sum_cell]
  simp only [mass, div_eq_mul_inv, ← Finset.sum_mul, ← Finset.mul_sum]
  rw [Partition.sum_len, Partition.sum_len,
    (r.age_spec i).first, (r.age_spec i).last, sub_zero]

lemma sum_mass_le (i) : ∑ c, r.mass i c ≤ r.radius := by
  rw [sum_mass]
  money [r.col_span_le i]

lemma sum_vol_le_one : ∑ m, r.vol m ≤ 1 := by
  have h := r.sum_vol_pi (fun _ ↦ Finset.univ)
  rw [Fintype.piFinset_univ] at h
  rw [h]
  exact Finset.prod_le_one₀ (fun i _ ↦ Finset.sum_nonneg fun c _ ↦ (r.mass_pos i c).le)
    (fun i _ ↦ (r.sum_mass_le i).trans (by money))

variable (j : r.J)

lemma fullLo_mark (i) : (r.col i).mark (r.fullLo j i) := by
  unfold fullLo
  split
  next h => subst i; exact r.col_spec.neg _
  next h => rw [← (r.col_unit_bounds h).1]; exact (r.col i).mark_first

lemma fullHi_mark (i) : (r.col i).mark (r.fullHi j i) := by
  unfold fullHi
  split
  next h => subst i; exact r.col_spec.pos _
  next h => rw [← (r.col_unit_bounds h).2]; exact (r.col i).mark_last

lemma fullLo_le_fullHi (i) : r.fullLo j i ≤ r.fullHi j i := by
  unfold fullLo fullHi
  split <;> money

lemma initial_subset_full (i) : r.initial j i ⊆ r.full j i :=
  r.rect_mono i le_rfl le_rfl (by money)

lemma sum_mass_full (i) :
    ∑ c ∈ r.full j i, r.mass i c = (if i = 0 then 2 else 1) * r.v j i := by
  rw [full, r.sum_mass_rect _ (r.fullLo_mark ..) (r.fullHi_mark ..)
    ((r.age_spec i).H _) (r.fullLo_le_fullHi ..)]
  cases i using Fin.cases with
  | zero =>
    simp only [fullHi, fullLo, denom, ↓reduceIte, v_zero]
    change (_ - _) * r.ell j / _ = _
    ring
  | succ i =>
    simp only [fullHi, fullLo, denom, ite_eq_right i.succ_ne_zero, v_succ, sub_zero, one_mul]
    rfl

lemma sum_mass_initial (i) :
    ∑ c ∈ r.initial j i, r.mass i c = r.eps * ((if i = 0 then 2 else 1) * r.v j i) := by
  rw [← r.sum_mass_full, initial, full,
    r.sum_mass_rect _ (r.fullLo_mark ..) (r.fullHi_mark ..)
      ((r.age_spec i).eps _) (r.fullLo_le_fullHi ..),
    r.sum_mass_rect _ (r.fullLo_mark ..) (r.fullHi_mark ..)
      ((r.age_spec i).H _) (r.fullLo_le_fullHi ..)]
  ring

lemma sum_vol_full :
    ∑ m ∈ Fintype.piFinset (r.full j), r.vol m = 2 * r.vprod j := by
  rw [sum_vol_pi]
  simp_rw [sum_mass_full, Finset.prod_mul_distrib]
  simp [vprod]

lemma room_le_one (i m) : r.room j i m ≤ 1 :=
  sub_le_self _ (Finset.sum_nonneg fun _ _ ↦ div_nonneg (r.age_hi_pos ..).le (r.H_pos ..).le)

lemma raw_le_one (m) : r.raw j m ≤ 1 := by
  unfold raw
  refine max_le (sub_le_self _ ?_) zero_le_one
  exact Finset.sum_nonneg fun _ _ ↦ div_nonneg (r.age_hi_pos ..).le (r.H_pos ..).le

lemma age_lt_of_raw {m} (h : r.raw j m ≠ 0) (i) :
    (r.age i).hi (m i).age < r.H j i := by
  have hp := lt_of_le_of_ne (r.raw_nonneg j m) (Ne.symm h)
  rw [raw, lt_max_iff, sub_pos] at hp
  apply (div_lt_one (r.H_pos j i)).mp
  exact lt_of_le_of_lt (Finset.single_le_sum
    (f := fun l ↦ (r.age l).hi (m l).age / r.H j l)
    (fun _ _ ↦ div_nonneg (r.age_hi_pos ..).le (r.H_pos ..).le) (Finset.mem_univ i))
    (hp.resolve_right (lt_irrefl _))

attribute [scoped money_add raw] raw_nonneg raw_le_one

variable (bin : Fin r.n) (g : r.Grid)

lemma bandLo_mark (i) : (r.col i).mark (r.bandLo j bin g i) := by
  unfold bandLo
  split
  next h => subst i; exact r.col_spec.band_lo ..
  next h => rw [← (r.col_unit_bounds h).1]; exact (r.col i).mark_first

lemma bandHi_mark (i) : (r.col i).mark (r.bandHi j bin g i) := by
  unfold bandHi
  split
  next h => subst i; exact r.col_spec.band_hi ..
  next h => rw [← (r.col_unit_bounds h).2]; exact (r.col i).mark_last

lemma bandLo_le_bandHi (i) : r.bandLo j bin g i ≤ r.bandHi j bin g i := by
  unfold bandLo bandHi
  split <;> money

lemma band_length :
    r.bandHi j bin g 0 - r.bandLo j bin g 0 = r.ell j := by
  simp only [bandHi, bandLo, ↓reduceIte]
  ring

lemma band_subset_full (i) : r.band j bin g i ⊆ r.full j i :=
  r.rect_mono i (by unfold fullLo bandLo; split <;> money)
    (by unfold bandHi fullHi; split <;> money) le_rfl

lemma band_eq_full {i} (h : i ≠ 0) : r.band j bin g i = r.full j i := by
  simp [band, full, bandLo, bandHi, fullLo, fullHi, h]

lemma sum_mass_band (i) :
    ∑ c ∈ r.band j bin g i, r.mass i c = r.v j i := by
  by_cases h : i = 0
  · subst i
    rw [band, r.sum_mass_rect _ (r.bandLo_mark ..) (r.bandHi_mark ..)
      ((r.age_spec 0).H _) (r.bandLo_le_bandHi ..),
      band_length, denom, ite_eq_left rfl, v_zero, pow_two]
    rfl
  · rw [r.band_eq_full j bin g h, sum_mass_full, ite_eq_right h, one_mul]

lemma sum_vol_band :
    ∑ m ∈ Fintype.piFinset (r.band j bin g), r.vol m = r.vprod j := by
  simp only [sum_vol_pi, sum_mass_band, vprod]

lemma score_le_one (m) : r.score j bin g m ≤ 1 :=
  (r.score_le_raw ..).trans (r.raw_le_one ..)

attribute [scoped money_add score] score_nonneg score_le_one

lemma mem_full_iff_of_ne {i} (h : i ≠ 0) {c} :
    c ∈ r.full j i ↔ (r.age i).hi c.age ≤ r.H j i := by
  rw [full, mem_rect, fullLo, fullHi, ite_eq_right h, ite_eq_right h,
    ← (r.col_unit_bounds h).1, ← (r.col_unit_bounds h).2,
    Partition.cells_all, and_iff_right (Finset.mem_univ _)]

lemma band_of_score {m} (h : r.score j bin g m ≠ 0) (i) : m i ∈ r.band j bin g i := by
  unfold score at h
  split at h
  next h0 =>
    by_cases hi : i = 0
    · subst i; exact h0
    rw [r.band_eq_full j bin g hi]
    exact (r.mem_full_iff_of_ne j hi).mpr (r.age_lt_of_raw j h i).le
  · contradiction

lemma score_pi (m) : r.score j bin g m =
    if m ∈ Fintype.piFinset (r.band j bin g) then r.raw j m else 0 := by
  split
  next h => exact ite_eq_left (Fintype.mem_piFinset.mp h 0)
  next h => exact of_not_not fun h' ↦ h (Fintype.mem_piFinset.mpr (r.band_of_score j bin g h'))

lemma score_column (m) : r.score j bin g m =
    if (m 0).col ∈ (r.col 0).cells (r.bandLo j bin g 0) (r.bandHi j bin g 0)
    then r.raw j m else 0 := by
  by_cases h : r.raw j m = 0
  · simp [score, h]
  simp only [score, band, mem_rect, and_iff_left (r.age_lt_of_raw j h 0).le]

lemma sum_column (f : r.Cells → ℝ)
    (hind : ∀ m a x y, f (r.fill 0 m ⟨x,a⟩) = f (r.fill 0 m ⟨y,a⟩))
    {l u} (hl : (r.col 0).mark l) (hu : (r.col 0).mark u) (hle : l ≤ u) :
    (∑ m, if (m 0).col ∈ (r.col 0).cells l u then f m * r.vol m else 0) =
      (u-l) / (2*r.radius) * ∑ m, f m * r.vol m := by
  refine r.sum_on_columns 0 f hind _ _ ?_
  rw [(r.col 0).sum_len_cells hl hu hle, r.col_spec.first, r.col_spec.last,
    sub_neg_eq_add, ← two_mul, div_mul_cancel₀ _ (by money)]

lemma sd_sq :
    (r.sd j)^2 = (r.ell j / (2*r.radius)) * ∑ m, (r.raw j m)^2 * r.vol m := by
  refine Real.sq_sqrt (mul_nonneg (by money) (Finset.sum_nonneg fun m _ ↦ ?_))
  exact mul_nonneg (sq_nonneg _) (r.vol_pos m).le

lemma sum_score : ∑ m, r.score j bin g m * r.vol m = r.mean j := by
  simp only [score_column, ite_mul, zero_mul]
  rw [r.sum_column (r.raw j) _ (r.bandLo_mark ..) (r.bandHi_mark ..)
      (r.bandLo_le_bandHi ..), band_length, mean]
  intros
  rw [raw_fill, raw_fill]

lemma sum_score_sq : ∑ m, (r.score j bin g m)^2 * r.vol m = (r.sd j)^2 := by
  simp only [score_column, apply_ite (·^2), zero_pow (by decide : 2 ≠ 0), ite_mul, zero_mul]
  rw [r.sum_column (fun m ↦ (r.raw j m)^2) _ (r.bandLo_mark ..) (r.bandHi_mark ..)
      (r.bandLo_le_bandHi ..), band_length, sd_sq]
  intros
  rw [raw_fill, raw_fill]

private lemma sum_score_mul_of_le (bin' g')
    (hle : r.offset bin g ≤ r.offset bin' g') :
    ∑ m, r.score j bin g m * r.score j bin' g' m * r.vol m =
      (1 + (r.offset bin g - r.offset bin' g')) * (r.sd j)^2 := by
  have hlo : r.bandLo j bin g 0 ≤ r.bandLo j bin' g' 0 := by
    simp only [bandLo, ↓reduceIte]; money
  have hhi : r.bandHi j bin g 0 ≤ r.bandHi j bin' g' 0 := by
    simp only [bandHi, ↓reduceIte]; money
  have hmid : r.bandLo j bin' g' 0 ≤ r.bandHi j bin g 0 := by
    simp only [bandLo, bandHi, ↓reduceIte]; money
  calc
    _ = ∑ m, if (m 0).col ∈ (r.col 0).cells (r.bandLo j bin' g' 0) (r.bandHi j bin g 0)
          then (r.raw j m)^2 * r.vol m else 0 := by
        refine Finset.sum_congr rfl fun m _ ↦ ?_
        simp only [score_column, Partition.mem_cells, ite_mul, zero_mul]
        simp only [mul_ite, ite_mul, mul_zero, zero_mul, ← ite_and, sq]
        refine if_congr ?_ rfl rfl
        exact ⟨fun h ↦ ⟨h.2.1,h.1.2⟩,
          fun h ↦ ⟨⟨hlo.trans h.1,h.2⟩,⟨h.1,h.2.trans hhi⟩⟩⟩
    _ = _ := by
        rw [r.sum_column (fun m ↦ (r.raw j m)^2) _ (r.bandLo_mark ..) (r.bandHi_mark ..) hmid]
        · simp only [bandLo, bandHi, ↓reduceIte, sd_sq]
          ring
        · intros
          rw [raw_fill, raw_fill]

lemma sum_score_mul (bin' g') :
    ∑ m, r.score j bin g m * r.score j bin' g' m * r.vol m =
      (1 - |r.offset bin g - r.offset bin' g'|) * (r.sd j)^2 := by
  rcases le_total (r.offset bin g) (r.offset bin' g') with h | h
  · rw [sum_score_mul_of_le r j bin g bin' g' h, abs_of_nonpos (sub_nonpos.mpr h), sub_neg_eq_add]
  · simp_rw [mul_comm (r.score j bin g _) (r.score j bin' g' _)]
    rw [sum_score_mul_of_le r j bin' g' bin g h, abs_sub_comm,
      abs_of_nonpos (sub_nonpos.mpr h), sub_neg_eq_add]

lemma sum_raw_band :
    ∑ m ∈ Fintype.piFinset (r.band j bin g), r.raw j m * r.vol m = r.mean j := by
  rw [← r.sum_score j bin g]
  simp only [score_pi, ite_mul, zero_mul, ← Finset.sum_filter, Finset.filter_mem_eq_inter,
    Finset.univ_inter]

lemma sum_raw_sq_band :
    ∑ m ∈ Fintype.piFinset (r.band j bin g), (r.raw j m)^2 * r.vol m = (r.sd j)^2 := by
  rw [← r.sum_score_sq j bin g]
  simp only [score_pi, apply_ite (·^2), zero_pow (by decide : 2 ≠ 0), ite_mul, zero_mul,
    ← Finset.sum_filter, Finset.filter_mem_eq_inter, Finset.univ_inter]

variable {r j}

lemma Moments.mean_pos (h : r.Moments j) : 0 < r.mean j := by money

lemma Moments.sd_pos (h : r.Moments j) : 0 < r.sd j := by money

end OAI.NumberTheory.BSD.C04.G.Round
