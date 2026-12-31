module

public import OAI.NumberTheory.Langlands.BlochKato.TP.CMP.Cello.Pack
import Mathlib.Data.Finset.Max
import Mathlib.Tactic.Linarith

/-!
# Packed eligibility: margins and stability

See II `TR:state`. Here we use closed score thresholds, with `Band`
packed upper bound (ja), outer lower +offset. The gap suffices to
keep the earlier packed set a prefix; outside margin improves for an
earlier state just as in II.
-/

@[expose] public section

noncomputable section

set_option autoImplicit false

namespace OAI.NumberTheory.Langlands.BlochKato.TP.CMP.Cello

abbrev Times := ℕ → ℝ

namespace Pack

variable {D : Deck} {A B : Pack D} {i : ℕ}
variable {I J : Finset ℕ} {t t' : Times} {x x' m m' : ℝ}

/-- Reference time. -/
def refTime (A : Pack D) (t : Times) : ℝ := t A.r - A.offset

def lag (A : Pack D) (t : Times) (i : ℕ) : ℝ := t i - A.refTime t

@[simp]
lemma lag_root : A.lag t A.r = A.offset := by simp [lag, refTime]

lemma lag_eq : A.lag t i = t i - t A.r + A.offset := by
  unfold lag refTime
  linarith

lemma lag_sub_lag (i j : ℕ) : A.lag t i - A.lag t j = t i - t j := by
  unfold lag
  linarith

lemma lag_diff : A.lag t i - B.lag t i = B.refTime t - A.refTime t := by
  unfold lag
  linarith

/-- Lag band at score threshold m. The root inequality bounds m by ρ. -/
def Band (A : Pack D) (m : ℝ) (i : ℕ) (x : ℝ) : Prop :=
  if i ∈ A.U then
    -D.ρ + m ≤ x - A.offset ∧ x - A.offset ≤ A.rise - m
  else
    A.rise + A.offset + m ≤ x - A.offset

lemma band_of_mem (hi : i ∈ A.U) :
    A.Band m i x ↔ -D.ρ + m ≤ x - A.offset ∧ x - A.offset ≤ A.rise - m := by
  simp [Band, hi]

lemma band_of_notMem (hi : i ∉ A.U) :
    A.Band m i x ↔ A.rise + A.offset + m ≤ x - A.offset := by
  simp [Band, hi]

lemma band_root (hm : m ≤ D.ρ) : A.Band m A.r A.offset := by
  rw [band_of_mem A.root]
  constructor
  · linarith
  · linarith [A.rise_lb, D.scales]

lemma band_outside (hi : i ∉ A.U) (hx : 1/4 ≤ x) (hm : m ≤ D.ρ) : A.Band m i x := by
  rw [band_of_notMem hi]
  linarith [A.rise_ub, A.offset_ub, D.scales]

lemma Band.stable (h : A.Band m i x) (hn : |x' - x| ≤ m - m') : A.Band m' i x' := by
  rw [abs_le] at hn
  by_cases hi : i ∈ A.U
  · rw [band_of_mem hi] at h ⊢
    constructor <;> linarith
  · rw [band_of_notMem hi] at h ⊢
    linarith

lemma Band.weaken (h : A.Band m i x) (hm : m' ≤ m) : A.Band m' i x :=
  h.stable (by rw [sub_self, abs_zero]; linarith)

lemma Band.lower (h : A.Band m i x) : -D.ρ + m ≤ x - A.offset := by
  unfold Band at h
  split at h
  · exact h.1
  · linarith [A.offset_lb, A.rise_lb, D.scales]

lemma Band.pos (h : A.Band m i x) (hm : -D.ρ ≤ m) : 0 < x := by
  linarith [h.lower, A.offset_lb, D.scales]

lemma Band.small (h : A.Band m i x) (hm : -D.ρ ≤ m) (hi : i ∈ A.U) : x ≤ 1/5 := by
  linarith [(band_of_mem hi).mp h, A.offset_ub, A.rise_ub, D.scales]

/-- A applies to J and has score at least m. -/
structure Score (A : Pack D) (J : Finset ℕ) (t : Times) (m : ℝ) : Prop where
  sub : A.U ⊆ J
  band {i : ℕ} : i ∈ J → A.Band m i (A.lag t i)

namespace Score

variable (h : A.Score J t m)

include h

lemma weaken (hm : m' ≤ m) : A.Score J t m' :=
  ⟨h.sub, fun hi => (h.band hi).weaken hm⟩

lemma restrict (hi : A.U ⊆ I) (hij : I ⊆ J) : A.Score I t m :=
  ⟨hi, fun hi => h.band (hij hi)⟩

lemma stable (hn : ∀ i ∈ J, |A.lag t' i - A.lag t i| ≤ m - m') : A.Score J t' m' :=
  ⟨h.sub, fun hi => (h.band hi).stable (hn _ hi)⟩

lemma root : A.r ∈ J := h.sub A.root

lemma lower (hi : i ∈ J) : -D.ρ + m ≤ t i - t A.r := by
  simpa [lag_eq] using (h.band hi).lower

lemma upper (hi : i ∈ A.U) : t i - t A.r ≤ A.rise - m := by
  simpa [lag_eq] using ((band_of_mem hi).mp (h.band (h.sub hi))).2

lemma outside (hi : i ∈ J) (ho : i ∉ A.U) :
    A.rise + A.offset + m ≤ t i - t A.r := by
  simpa [lag_eq] using (band_of_notMem ho).mp (h.band hi)

lemma le_ρ : m ≤ D.ρ := by linarith [h.lower h.root]

end Score

abbrev Possible (A : Pack D) (J : Finset ℕ) (t : Times) : Prop :=
  A.Score J t (-D.ρ)

abbrev High (A : Pack D) (J : Finset ℕ) (t : Times) : Prop :=
  A.Score J t (D.ρ / 2)

lemma High.possible (h : A.High J t) : A.Possible J t :=
  h.weaken (by linarith [D.ρ_pos])

namespace Score

variable (h : A.Possible J t) (g : B.Possible J t)

include h g

lemma root_mem : B.r ∈ A.U := by
  by_contra e
  linarith [h.outside g.root e, g.lower h.root, A.offset_lb, A.rise_lb, D.scales]

lemma pack_subset (hBA : B ≤ A) : B.U ⊆ A.U := by
  intro i hi
  by_contra e
  linarith [h.outside (g.sub hi) e, g.upper hi, g.lower h.root,
    rise_le (q_mono hBA), A.offset_lb, D.scales]

lemma strict (hBA : B < A) : B.q < A.q := by
  by_contra! e
  have e' := Finset.eq_of_subset_of_card_le (h.pack_subset g hBA.le) (card_mono e)
  exact hBA.ne (eq_of e' (le_antisymm (q_mono hBA.le) e))

lemma drop (hBA : B < A) : D.δ * 3/4 ≤ B.refTime t - A.refTime t := by
  unfold refTime
  linarith [h.lower g.root, offset_add_le (h.strict g hBA), D.scales]

omit g in
/-- The score of an earlier-state candidate can be tested on A's packed set alone. -/
lemma earlier (hBA : B < A) (hm : -D.ρ ≤ m) :
    B.Score A.U t m ↔ B.Score J t m := by
  constructor
  · intro hb
    refine ⟨hb.sub.trans h.sub, fun {i} hi => ?_⟩
    by_cases ha : i ∈ A.U
    · exact hb.band ha
    rw [band_of_notMem (show i ∉ B.U from fun he => ha (hb.sub he)), lag_eq]
    have hq := (h.restrict Finset.Subset.rfl h.sub).strict (hb.weaken hm) hBA
    linarith [h.outside hi ha, hb.lower A.root, offset_add_le hq, rise_le hq.le, D.scales]
  · intro hb
    exact hb.restrict (h.pack_subset (hb.weaken hm) hBA.le) h.sub

end Score

variable {C : Pack D} {ε : ℝ}

lemma Score.perturb (h : A.Score I t m) (he : m' + 2 * ε ≤ m)
    (hn : ∀ i ∈ I, |C.lag t' i - C.lag t i| ≤ ε) : A.Score I t' m' := by
  apply h.stable
  intro i hi
  have hl := abs_le.mp (hn i hi)
  have hr := abs_le.mp (hn _ h.root)
  unfold lag refTime at *
  rw [abs_le]
  constructor <;> linarith

lemma drop_perturb (hn : |A.lag t' B.r - A.lag t B.r| ≤ ε) :
    B.refTime t - A.refTime t - ε ≤ B.refTime t' - A.refTime t' := by
  rw [abs_le] at hn
  unfold lag refTime at *
  linarith

/-! ## Existence

Greedy construction by taking a largest packed set with the prescribed
upper bound. In the incoming lemma, when some vertex of I is early, apply
this just to the remaining packed vertices on I. -/

lemma exists_score (hJ : J ⊆ D.base) (hne : J.Nonempty) (t : Times) :
    ∃ B : Pack D, B.Score J t D.ρ := by
  classical
  obtain ⟨r, hr, hmin⟩ := J.exists_min_image t hne
  let sets := J.powerset.filter fun U => r ∈ U ∧
    ∀ i ∈ U, t i - t r ≤ D.pitch * U.card - D.ρ
  have hn : sets.Nonempty := by
    refine ⟨{r}, ?_⟩
    simpa [sets, hr] using (show 0 ≤ D.pitch - D.ρ by linarith [D.scales])
  obtain ⟨U, hU, hmax⟩ := sets.exists_max_image Finset.card hn
  obtain ⟨hj, hru, hi⟩ := Finset.mem_filter.mp hU
  have hu := Finset.mem_powerset.mp hj
  let B : Pack D := ⟨U, r, hu.trans hJ, hru⟩
  refine ⟨B, hu, fun {i} hiJ => ?_⟩
  rw [lag_eq]
  by_cases hbi : i ∈ B.U
  · rw [band_of_mem hbi, add_sub_cancel_right]
    change -D.ρ + D.ρ ≤ t i - t r ∧ _
    exact ⟨by linarith [hmin i hiJ], hi i hbi⟩
  rw [band_of_notMem hbi, add_sub_cancel_right]
  change D.pitch * U.card + B.offset + D.ρ ≤ t i - t r
  change i ∉ U at hbi
  by_contra! e
  have bigger : insert i U ∈ sets := by
    refine Finset.mem_filter.mpr ⟨Finset.mem_powerset.mpr (Finset.insert_subset hiJ hu),
      Finset.mem_insert_of_mem hru, fun j hj => ?_⟩
    rw [Finset.card_insert_of_notMem hbi, Nat.cast_add, Nat.cast_one]
    rcases Finset.mem_insert.mp hj with rfl|hj
    · linarith [B.offset_ub, D.scales]
    · linarith [hi j hj, D.pitch_pos]
  have hle := hmax _ bigger
  rw [Finset.card_insert_of_notMem hbi] at hle
  omega

lemma exists_high (hJ : J ⊆ D.base) (hne : J.Nonempty) (t : Times) :
    ∃ B : Pack D, B.High J t := by
  obtain ⟨B, h⟩ := exists_score hJ hne t
  exact ⟨B, h.weaken (by linarith [D.ρ_pos])⟩

/-- Adding packed vertices from I to J (i.e., some added vertex
belongs to A's packed set). There is a state on I with full score,
sufficient drop to A, and if the root of A is old then the state is
strictly earlier. -/
lemma Score.incoming (h : A.Possible J t) (hI : I ⊆ D.base) (hne : I.Nonempty)
    (hij : I ⊆ J) (hm : ¬ A.U ⊆ I) :
    ∃ B : Pack D, B.Score I t D.ρ ∧ D.δ * 3/4 ≤ B.refTime t - A.refTime t ∧
      (A.r ∈ I → B.q < A.q) := by
  by_cases he : ∃ i ∈ I, t i - t A.r ≤ D.pitch/4
  · obtain ⟨i, hi, hei⟩ := he
    have he : i ∈ I ∩ A.U := by
      refine Finset.mem_inter.mpr ⟨hi, ?_⟩
      by_contra ho
      linarith [h.outside (hij hi) ho, A.offset_lb, A.rise_lb, D.scales]
    obtain ⟨B, hb⟩ := exists_score (Finset.inter_subset_left.trans hI) ⟨i, he⟩ t
    have hbi := hb.sub.trans Finset.inter_subset_left
    have hba := hb.sub.trans Finset.inter_subset_right
    have hcard : B.U.card < A.U.card := Finset.card_lt_card
      ⟨hba, fun e => hm (e.trans hbi)⟩
    have hq := q_lt hcard
    refine ⟨B, ⟨hbi, fun {j} hj => ?_⟩, ?_, fun _ => hq⟩
    · by_cases ha : j ∈ A.U
      · exact hb.band (Finset.mem_inter.mpr ⟨hj, ha⟩)
      rw [band_of_notMem (show j ∉ B.U from fun e => ha (hba e)), lag_eq]
      have hr : B.rise + D.pitch ≤ A.rise := by
        unfold rise
        rw [← mul_add_one]
        exact mul_le_mul_of_nonneg_left (by exact_mod_cast hcard) D.pitch_pos.le
      linarith [h.outside (hij hj) ha, hb.lower he, offset_add_le hq, D.scales]
    · unfold refTime
      linarith [h.lower (hij (hbi B.root)), offset_add_le hq, D.scales]
  · push Not at he
    obtain ⟨B, hb⟩ := exists_score hI hne t
    refine ⟨B, hb, ?_, fun hr => ?_⟩
    · unfold refTime
      linarith [he _ hb.root, A.offset_lb, B.offset_ub, D.scales]
    · linarith [he _ hr, D.pitch_pos]

end Pack

end OAI.NumberTheory.Langlands.BlochKato.TP.CMP.Cello
