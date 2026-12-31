module

public import OAI.NumberTheory.Langlands.Digit.Ordinary
public import OAI.NumberTheory.Langlands.Digit.API

/-!
# Geometry laws for ordinary digit lattices
-/

@[expose] public section

set_option autoImplicit false

noncomputable section

namespace OAI.NumberTheory.Langlands.Digit.Scale


open Set Filter
open scoped Topology

/-! ### Rates -/

variable (s : Scale)

/-- Normalization for lengths. -/
abbrev den (i : ℕ) : ℝ := (s.n i : ℝ)^2 * s.M i

/-- Normalization for squared distance. -/
abbrev den3 (i : ℕ) : ℝ := (s.n i : ℝ)^3 * s.M i

lemma pos_n : ∀ᶠ i in s.l, (0 : ℝ) < s.n i :=
  (s.tends.eventually (eventually_gt_atTop 0)).mono fun _ h => Nat.cast_pos.mpr h

lemma pos_den : ∀ᶠ i in s.l, 0 < s.den i :=
  (s.pos_n.and s.pos).mono fun _ h => mul_pos (sq_pos_of_pos h.1) h.2

lemma pos_den3 : ∀ᶠ i in s.l, 0 < s.den3 i :=
  (s.pos_n.and s.pos).mono fun _ h => mul_pos (pow_pos h.1 _) h.2

lemma pos_nM : ∀ᶠ i in s.l, 0 < s.n i * s.M i :=
  (s.pos_n.and s.pos).mono fun _ h => mul_pos h.1 h.2

lemma tendsto_of_bounded {f : ℕ → ℝ} (a b : ℝ) (h : ∀ᶠ i in s.l, f i ∈ Icc a b) :
    Tendsto f s.l (𝓝 (limUnder s.l f)) := by
  obtain ⟨x, -, hx⟩ := (isCompact_Icc (a := a) (b := b)).ultrafilter_le_nhds
    (s.u.map f) (le_principal_iff.mpr h)
  change Tendsto f s.l (𝓝 x) at hx
  rwa [hx.limUnder_eq]

section

variable (D E : ℕ → Type)

/-- Class wrapper around `FiniteRate`. -/
class Rate : Prop where
  finite : s.FiniteRate D

lemma finiteRate [s.Rate D] : s.FiniteRate D := Rate.finite

/-- Sequence in `rate`. -/
abbrev ratio (i : ℕ) := Real.log (Nat.card (D i)) / (s.n i * s.M i)

lemma ratio_nonneg : ∀ᶠ i in s.l, 0 ≤ s.ratio D i := by
  filter_upwards [s.pos_nM] with i hi
  refine div_nonneg ?_ hi.le
  cases Nat.card (D i)
  · simp
  · exact Real.log_nonneg (by exact_mod_cast Nat.succ_pos _)

lemma tendsto_rate [s.Rate D] : Tendsto (s.ratio D) s.l (𝓝 (s.rate D)) := by
  obtain ⟨C, h⟩ := s.finiteRate D
  apply s.tendsto_of_bounded 0 C
  filter_upwards [h, s.pos_nM, s.ratio_nonneg D] with i hi hp hn
  exact ⟨hn, (div_le_iff₀ hp).mpr hi⟩

lemma rate_nonneg [s.Rate D] : 0 ≤ s.rate D :=
  ge_of_tendsto (s.tendsto_rate D) (s.ratio_nonneg D)

variable {s D E}

lemma Rate.of_tendsto {r : ℝ} (h : Tendsto (s.ratio D) s.l (𝓝 r)) : s.Rate D := by
  refine ⟨r + 1, ?_⟩
  filter_upwards [s.pos_nM, h.eventually_lt_const (lt_add_one r)] with i hp hi
  exact (div_le_iff₀ hp).mp hi.le

lemma Rate.of_card [s.Rate E] (h : ∀ᶠ i in s.l, Nat.card (D i) ≤ Nat.card (E i)) :
    s.Rate D := by
  obtain ⟨C, hC⟩ := s.finiteRate E
  refine ⟨C, ?_⟩
  filter_upwards [hC, h] with i hc hi
  refine le_trans ?_ hc
  rcases Nat.eq_zero_or_pos (Nat.card (D i)) with hd|hd
  · rw [hd, Nat.cast_zero, Real.log_zero]
    rcases Nat.eq_zero_or_pos (Nat.card (E i)) with he|he
    · simp [he]
    exact Real.log_nonneg (by exact_mod_cast he)
  exact Real.log_le_log (Nat.cast_pos.mpr hd) (Nat.cast_le.mpr hi)

lemma Rate.of_injective [s.Rate E] [∀ i, Finite (E i)]
    {f : ∀ i, D i → E i} (h : ∀ᶠ i in s.l, Function.Injective (f i)) : s.Rate D :=
  Rate.of_card (E := E) (h.mono fun _ hi => Nat.card_le_card_of_injective _ hi)

lemma Rate.of_surjective [s.Rate E] [∀ i, Finite (E i)]
    {f : ∀ i, E i → D i} (h : ∀ᶠ i in s.l, Function.Surjective (f i)) : s.Rate D :=
  Rate.of_card (E := E) (h.mono fun _ hi => Nat.card_le_card_of_surjective _ hi)

variable (s D E) [∀ i, Finite (D i)] [∀ i, Finite (E i)] [s.Rate D] [s.Rate E]
variable [∀ i, Nonempty (D i)] [∀ i, Nonempty (E i)]

lemma tendsto_rate_prod :
    Tendsto (s.ratio fun i => D i × E i) s.l (𝓝 (s.rate D + s.rate E)) :=
  ((s.tendsto_rate D).add (s.tendsto_rate E)).congr' <| Eventually.of_forall fun i => by
    simp only [ratio, Nat.card_prod, Nat.cast_mul]
    rw [Real.log_mul, add_div] <;> exact (Nat.cast_pos.mpr Nat.card_pos).ne'

instance : s.Rate (fun i => D i × E i) := Rate.of_tendsto (s.tendsto_rate_prod D E)

lemma rate_prod : s.rate (fun i => D i × E i) = s.rate D + s.rate E :=
  (s.tendsto_rate_prod D E).limUnder_eq

end

section

variable {ι : Type} (D : ι → ℕ → Type)
  [∀ j i, Finite (D j i)] [∀ j i, Nonempty (D j i)] [∀ j, s.Rate (D j)]

lemma tendsto_rate_pi [Fintype ι] :
    Tendsto (s.ratio fun i => ∀ j, D j i) s.l (𝓝 (∑ j, s.rate (D j))) :=
  (tendsto_finsetSum _ fun j _ => s.tendsto_rate (D j)).congr' <| Eventually.of_forall fun i => by
    simp only [ratio, Nat.card_pi, Nat.cast_prod]
    rw [Real.log_prod, Finset.sum_div]
    exact fun _ _ => (Nat.cast_pos.mpr Nat.card_pos).ne'

instance [Finite ι] : s.Rate (fun i => ∀ j, D j i) := by
  let := Fintype.ofFinite ι
  exact Rate.of_tendsto (s.tendsto_rate_pi D)

lemma rate_pi [Fintype ι] : s.rate (fun i => ∀ j, D j i) = ∑ j, s.rate (D j) :=
  (s.tendsto_rate_pi D).limUnder_eq

end

/-! ### Bounds -/

variable {s}
variable {p : ℕ} [Fact p.Prime]
variable {D : ℕ → Type} [∀ i, AddCommGroup (D i)]
variable {a b c d t : ℝ} {U V : OShell p D}

local notation "G" => s.geom p D
local notation "g" i:max => physical p (D i)

abbrev Valid (s : Scale) (U : OShell p D) : Prop := (s.geom p D).valid U

lemma Between.valid (h : s.Between a b U) : s.Valid U := ⟨_, _, h⟩

lemma Valid.eventually (h : s.Valid U) : ∀ᶠ i in s.l, IsShell (U i) := by
  obtain ⟨_, _, h⟩ := h
  exact h.mono fun _ hi => hi.1

lemma Between.mono (h : s.Between a b U) (ha : c ≤ a) (hb : b ≤ d) :
    s.Between c d U := by
  filter_upwards [h, s.pos_n] with i hi hp
  exact ⟨hi.1, hi.2.mono (by gcongr) (by gcongr)⟩

lemma Valid.pair {E : ℕ → Type} [∀ i, AddCommGroup (E i)] {W : OShell p E}
    (hU : s.Valid U) (hW : s.Valid W) :
    ∃ a b, a ≤ b ∧ s.Between a b U ∧ s.Between a b W := by
  obtain ⟨a, b, h⟩ := hU
  obtain ⟨c, d, h'⟩ := hW
  exact ⟨min a c, max (max b d) a, (min_le_left ..).trans (le_max_right ..),
    h.mono (min_le_left ..) ((le_max_left ..).trans (le_max_left ..)),
    h'.mono (min_le_right ..) ((le_max_right ..).trans (le_max_left ..))⟩

lemma Between.congr (h : s.Between a b U) (e : ∀ᶠ i in s.l, EqOn (U i) (V i) (slit p)) :
    s.Between a b V := by
  filter_upwards [h, e] with i hi he
  exact ⟨hi.1.congr he, hi.2.congr he⟩

lemma Valid.congr (h : s.Valid U) (e : ∀ᶠ i in s.l, EqOn (U i) (V i) (slit p)) :
    s.Valid V := by
  obtain ⟨_, _, h⟩ := h
  exact (h.congr e).valid

variable [API]
variable [∀ i, Finite (D i)] [∀ i, PPower p (D i)]

lemma between_std : s.Between 0 0 (G).std := by
  apply Eventually.of_forall
  intro i
  rw [mul_zero]
  exact ⟨isShellOn_std, betweenOn_std le_rfl le_rfl⟩

lemma valid_std : s.Valid (G).std := between_std.valid

lemma Between.sup (hU : s.Between a b U) (hV : s.Between a b V) :
    s.Between a b (U ⊔ V) := by
  filter_upwards [hU, hV] with i hu hv
  exact ⟨hu.1.sup hv.1, hu.2.sup hv.2⟩

lemma Between.inf (hU : s.Between a b U) (hV : s.Between a b V) :
    s.Between a b (U ⊓ V) := by
  filter_upwards [hU, hV] with i hu hv
  exact ⟨hu.1.inf hv.1, hu.2.inf hv.2⟩

lemma Valid.sup (hU : s.Valid U) (hV : s.Valid V) : s.Valid (U ⊔ V) := by
  obtain ⟨_, _, _, h, h'⟩ := hU.pair hV
  exact (h.sup h').valid

lemma Valid.inf (hU : s.Valid U) (hV : s.Valid V) : s.Valid (U ⊓ V) := by
  obtain ⟨_, _, _, h, h'⟩ := hU.pair hV
  exact (h.inf h').valid

lemma Between.delta (h : s.Between a b U) (ha : c ≤ t + a) (hb : t + b < d) :
    s.Between c d (s.delta t U) := by
  filter_upwards [h, s.pos_n] with i hi hp
  exact ⟨hi.1.delta _, hi.2.delta (by rw [← mul_add]; gcongr) (by rw [← mul_add]; gcongr)⟩

lemma Valid.delta (h : s.Valid U) (t : ℝ) : s.Valid (s.delta t U) := by
  obtain ⟨_, _, h⟩ := h
  exact (h.delta le_rfl (lt_add_one _)).valid

lemma Between.eventually_window (h : s.Between a b U) :
    ∀ᶠ i in s.l, (g i).Window (s.n i * a) (s.n i * b) (U i) :=
  Eventually.mono h fun _ hi => hi.2.window hi.1

lemma between_clip (hab : a ≤ b) (h : s.Valid U) :
    s.Between a b ((G).clip a b U) := by
  filter_upwards [h.eventually, s.pos_n] with i hi hp
  exact ⟨(g i).valid_clip (s.n i * a) (s.n i * b) hi, clip_betweenOn (by gcongr)⟩

/-! ### Passage to limits -/

variable [s.Rate D]

lemma tendsto_gap (hU : s.Valid U) (hV : s.Valid V) :
    Tendsto (fun i => (g i).gap (U i) (V i) / s.den i) s.l (𝓝 ((G).gap U V)) := by
  obtain ⟨a, b, hab, h, h'⟩ := hU.pair hV
  refine s.tendsto_of_bounded 0 ((b - a) * (s.rate D + 1)) ?_
  filter_upwards [h.eventually_window, h'.eventually_window, s.pos_den, s.pos_n, s.pos,
    (s.tendsto_rate D).eventually_lt_const (lt_add_one _)] with i hu hv hd hn hp hr
  refine ⟨div_nonneg ((g i).gap_nonneg hu.valid hv.valid) hd.le, ?_⟩
  refine le_trans (div_le_div_of_nonneg_right (hu.gap_le hv) hd.le)
    (le_trans (le_of_eq ?_) (mul_le_mul_of_nonneg_left hr.le (sub_nonneg.mpr hab)))
  rw [mass_physical, ← mul_sub, max_eq_left (mul_nonneg hn.le (sub_nonneg.mpr hab))]
  unfold den ratio
  field_simp

lemma tendsto_cost (h : s.Valid U) :
    Tendsto (fun i => (g i).cost (U i) / s.den i) s.l (𝓝 ((G).cost U)) := by
  simp only [Geometry.cost, sub_div]
  exact (tendsto_gap valid_std h).sub (tendsto_gap h valid_std)

lemma tendsto_rank (hU : s.Valid U) (hV : s.Valid V) :
    Tendsto (fun i => (g i).rank (U i) (V i) / s.den i) s.l (𝓝 ((G).rank U V)) := by
  simp only [Geometry.rank, add_div]
  exact (tendsto_gap hU hV).add (tendsto_gap hV hU)

lemma gap_zero_of_le (hU : s.Valid U) (hV : s.Valid V)
    (h : ∀ᶠ i in s.l, ∀ u ∈ slit p, U i u ≤ V i u) : (G).gap U V = 0 := by
  apply tendsto_nhds_unique_of_eventuallyEq (tendsto_gap hU hV) tendsto_const_nhds
  filter_upwards [hU.eventually, hV.eventually, h] with i hu hv hi
  exact div_eq_zero_iff.mpr (.inl (gapOn_of_le hu hv hi))

lemma Between.window (h : s.Between a b U) : (G).Window a b U where
  valid := h.valid
  lo := gap_zero_of_le h.valid (valid_std.delta _)
    (Eventually.mono h fun _ hi _ hx => (hi.2 hx).2)
  hi := gap_zero_of_le (valid_std.delta _) h.valid
    (Eventually.mono h fun _ hi _ hx => (hi.2 hx).1)

/-! ### Geometry laws -/

instance : (G).Laws where
  valid_std := valid_std
  valid_delta t _ h := Valid.delta h t
  valid_sup := Valid.sup
  valid_inf := Valid.inf
  mass_nonneg := s.rate_nonneg D
  gap_nonneg h k := ge_of_tendsto (tendsto_gap h k) (by
    filter_upwards [Valid.eventually h, Valid.eventually k, s.pos_den] with i hi ki hp
    exact div_nonneg ((g i).gap_nonneg hi ki) hp.le)
  gap_of_le h k hle := gap_zero_of_le h k (Eventually.of_forall fun i u _ => hle i u)
  gap_triangle h k l := le_of_tendsto_of_tendsto (tendsto_gap h l)
    ((tendsto_gap h k).add (tendsto_gap k l)) (by
      filter_upwards [Valid.eventually h, Valid.eventually k, Valid.eventually l,
        s.pos_den] with i hi ki li hp
      rw [← add_div]
      exact div_le_div_of_nonneg_right ((g i).gap_triangle hi ki li) hp.le)
  gap_sup h k := tendsto_nhds_unique_of_eventuallyEq (tendsto_gap (Valid.sup h k) k)
    (tendsto_gap h k) (by
      filter_upwards [Valid.eventually h, Valid.eventually k] with i hi ki
      exact congrArg (· / _) ((g i).gap_sup hi ki))
  gap_inf h k := tendsto_nhds_unique_of_eventuallyEq (tendsto_gap h (Valid.inf h k))
    (tendsto_gap h k) (by
      filter_upwards [Valid.eventually h, Valid.eventually k] with i hi ki
      exact congrArg (· / _) ((g i).gap_inf hi ki))
  cost_sub h k := tendsto_nhds_unique_of_eventuallyEq ((tendsto_cost h).sub (tendsto_cost k))
    ((tendsto_gap k h).sub (tendsto_gap h k)) (by
      filter_upwards [Valid.eventually h, Valid.eventually k] with i hi ki
      rw [← sub_div, ← sub_div, (g i).cost_sub hi ki])
  delta_zero U := funext fun i => by
    change (g i).delta (s.n i * 0) _ = _
    rw [mul_zero, Geometry.delta_zero]
  delta_antitone U _ _ h i := (g i).delta_antitone _ (mul_le_mul_of_nonneg_left h (by positivity))
  delta_delta_le t r U i := by
    change _ ≤ (g i).delta (s.n i * (t + r)) _
    rw [mul_add]
    exact (g i).delta_delta_le _ _ _
  delta_sup t U V := funext fun i => (g i).delta_sup (s.n i * t) _ _
  delta_inf t U V := funext fun i => (g i).delta_inf (s.n i * t) _ _
  gap_delta_delta t _ _ h k := tendsto_nhds_unique_of_eventuallyEq
    (tendsto_gap (Valid.delta h t) (Valid.delta k t)) (tendsto_gap h k) (by
      filter_upwards [Valid.eventually h, Valid.eventually k] with i hi ki
      exact congrArg (· / _) ((g i).gap_delta_delta (s.n i * t) hi ki))
  cost_delta t _ h := tendsto_nhds_unique_of_eventuallyEq
    (tendsto_cost (Valid.delta h t)) ((tendsto_cost h).add ((s.tendsto_rate D).const_mul t)) (by
      filter_upwards [Valid.eventually h, s.pos_n, s.pos] with i hi hn hp
      change (g i).cost ((g i).delta (s.n i * t) _) / _ = _
      rw [(g i).cost_delta _ hi, mass_physical, add_div]
      congr 1
      unfold den ratio
      field_simp)
  exists_window h := by
    obtain ⟨_, _, h⟩ := h
    exact ⟨_, _, h.window⟩

end OAI.NumberTheory.Langlands.Digit.Scale
