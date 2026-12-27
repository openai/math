module
public import OAI.NumberTheory.BirchSwinnertonDyer.BSD.P3.Timepiece.Recognition.Tangent.Lang
public import Mathlib.Tactic.FieldSimp

/-!
# Marker weights

The n-th coefficient itself will be a parameter. Read the
lower ramification of the action in terms of the ticket.
-/

@[expose] public noncomputable section

namespace OAI.NumberTheory.BirchSwinnertonDyer.BSD.P3.Timepiece.Recognition.Tangent

open PowerSeries IsUltrametricDist

variable {F : Type*} [NormedField F] [IsUltrametricDist F] {x y : F} {r : ℝ}

lemma ultra_add (hx : ‖x‖ ≤ r) (hy : ‖y‖ ≤ r) : ‖x+y‖ ≤ r :=
  (norm_add_le_max ..).trans (max_le hx hy)

lemma ultra_sub (hx : ‖x‖ ≤ r) (hy : ‖y‖ ≤ r) : ‖x-y‖ ≤ r :=
  sub_eq_add_neg x y ▸ ultra_add hx (by simpa using hy)

lemma ultra_add_eq (h : ‖y‖ < ‖x‖) : ‖x+y‖ = ‖x‖ := by
  rw [norm_add_eq_max_of_norm_ne_norm h.ne', max_eq_left h.le]

lemma ultra_sub_eq (h : ‖y‖ < ‖x‖) : ‖x-y‖ = ‖x‖ := by
  rw [sub_eq_add_neg]
  exact ultra_add_eq (by simpa using h)

lemma norm_absorb (h : ‖x-y‖ < ‖y‖) : ‖x‖ = ‖y‖ := by simpa using ultra_add_eq h

lemma norm_AS_big {q : ℕ} (hq : 1 < q) (h : 1 < ‖x^q - x‖) :
    1 < ‖x‖ ∧ ‖x^q - x‖ = ‖x‖ ^ q := by
  have hx : 1 < ‖x‖ := by
    by_contra! hn
    refine h.not_ge (ultra_sub ?_ hn)
    rw [norm_pow]; exact pow_le_one₀ (norm_nonneg _) hn
  refine ⟨hx, ?_⟩
  rw [ultra_sub_eq, norm_pow]
  rw [norm_pow]
  simpa using pow_lt_pow_right₀ hx hq

lemma ultraSum {ι : Type*} {s : Finset ι} {f : ι → F}
    (hr : 0 < r) (hf : ∀ i ∈ s, ‖f i‖ < r) : ‖∑ i ∈ s, f i‖ < r := by
  rcases s.eq_empty_or_nonempty with rfl|hs
  · simpa using hr
  obtain ⟨i, hi, h⟩ := exists_norm_finsetSum_le_of_nonempty hs f
  exact h.trans_lt (hf i hi)

variable {p : Nat.Primes} {m : ℕ} [CharP F p] {t : F}

def slots (p : Nat.Primes) (m n : ℕ) : ℕ := (digit p m - 1) * digit p m ^ n

lemma slots_pos (p : Nat.Primes) (hm : 0 < m) (n : ℕ) : 0 < slots p m n :=
  let h := digit_large p hm
  Nat.mul_pos (by omega) (pow_pos (by omega) _)

namespace Spool

variable (S : Spool p m t)
variable (hm : 0 < m) (ht : ‖t‖ < 1) (ht0 : t ≠ 0)
include hm ht ht0

omit ht ht0 [IsUltrametricDist F] in
lemma first : (coeff 0 S.f) ^ (digit p m - 1) = -t := by
  rw [coeff_zero_eq_constantCoeff]
  apply mul_right_cancel₀ S.cc
  rw [← pow_succ, Nat.sub_add_cancel (digit_large p hm).le,
    ← cc_wind, S.rule, map_mul, tab_cc]

private lemma weight_aux (n : ℕ) (h : ‖coeff n S.f‖ ^ slots p m n = ‖t‖) :
    ‖coeff (n+1) S.f‖ ^ digit p m = ‖coeff n S.f‖ := by
  have hlt : ‖coeff n S.f‖ < 1 := by
    by_contra! hn
    exact ht.not_ge (h ▸ one_le_pow₀ hn)
  have hlt' : ‖coeff (n+1) S.f‖ < 1 := by
    by_contra! hn
    have hl : ‖coeff (n+1) S.f‖ ≤ ‖coeff (n+1) S.f‖ ^ digit p m := by
      simpa using pow_le_pow_right₀ hn (digit_large p hm).le
    rw [← norm_pow, S.step, sub_eq_add_neg] at hl
    refine hl.not_gt ((norm_add_le_max ..).trans_lt (max_lt (hlt.trans_le hn) ?_))
    rw [norm_neg, norm_mul]
    exact mul_lt_of_lt_one_left (by positivity) ht
  rw [← norm_pow, S.step, ultra_sub_eq]
  rw [norm_mul]
  refine (mul_lt_of_lt_one_right (by positivity) hlt').trans_le ?_
  rw [← h]
  simpa using pow_le_pow_of_le_one (norm_nonneg _) hlt.le (slots_pos p hm n)

lemma mass (n : ℕ) : ‖coeff n S.f‖ ^ slots p m n = ‖t‖ := by
  induction n with
  | zero => rw [slots, pow_zero, mul_one, ← norm_pow, S.first hm, norm_neg]
  | succ n ih =>
    have : slots p m (n+1) = digit p m * slots p m n := by
      rw [slots, pow_succ', slots, mul_left_comm]
    rw [this, pow_mul, S.weight_aux hm ht ht0 _ ih, ih]

lemma weight (n : ℕ) : ‖coeff (n+1) S.f‖ ^ digit p m = ‖coeff n S.f‖ :=
  S.weight_aux hm ht ht0 _ (S.mass hm ht ht0 _)

lemma coeff_ne (n : ℕ) : coeff n S.f ≠ 0 := by
  intro hn
  have := S.mass hm ht ht0 n
  rw [hn, norm_zero, zero_pow (slots_pos p hm n).ne'] at this
  exact norm_ne_zero_iff.mpr ht0 this.symm

lemma small (n : ℕ) : ‖coeff n S.f‖ < 1 := by
  by_contra! hn
  exact ht.not_ge (S.mass hm ht ht0 n ▸ one_le_pow₀ hn)

lemma weight_mono : StrictMono fun n => ‖coeff n S.f‖ := by
  refine strictMono_nat_of_lt_succ fun n => ?_
  rw [← S.weight hm ht ht0 n]
  simpa using pow_lt_pow_right_of_lt_one₀ (norm_pos_iff.mpr (S.coeff_ne hm ht ht0 _))
    (S.small hm ht ht0 _) (digit_large p hm)

private lemma weight_mul {g : F⟦X⟧} (h : wind p m g = g)
    {d : ℕ} (hs : Start g d) {n : ℕ} (hd : d ≤ n) :
    ‖coeff n (g * S.f)‖ = ‖coeff (n-d) S.f‖ := by
  have hmemb : (d, n-d) ∈ Finset.antidiagonal n :=
    Finset.mem_antidiagonal.mpr (by dsimp; omega)
  have hnorm : ‖coeff d g * coeff (n-d) S.f‖ = ‖coeff (n-d) S.f‖ := by
    rw [norm_mul, norm_one_of_digit hm (fixed_digits h _) hs.2, one_mul]
  rw [coeff_mul, ← Finset.add_sum_erase _ _ hmemb, ultra_add_eq]
  · exact hnorm
  dsimp
  rw [hnorm]
  have hp := norm_pos_iff.mpr (S.coeff_ne hm ht ht0 (n-d))
  refine ultraSum hp ?_
  rintro ⟨i,j⟩ hij
  simp only [Finset.mem_erase, ne_eq, Prod.mk.injEq, Finset.mem_antidiagonal] at hij
  dsimp
  by_cases hi : i < d
  · rw [hs.1 _ hi, zero_mul, norm_zero]; exact hp
  rw [norm_mul]
  exact (mul_le_of_le_one_left (norm_nonneg _) (light_fixed hm h i)).trans_lt
    (S.weight_mono hm ht ht0 (by omega))

variable {σ : F →+* F} (hσ : σ t = t)
include hσ

omit hm ht ht0 hσ [IsUltrametricDist F] in
private lemma mutation (n : ℕ) :
    σ (coeff n S.f) - coeff n S.f = coeff n ((S.ticket σ - 1) * S.f) := by
  rw [← coeff_map, S.ticket_spec, sub_mul, one_mul, map_sub]

omit hm ht ht0 hσ [IsUltrametricDist F] in
lemma fixes_marker_of_silence {n : ℕ} (h : ∀ i ≤ n, coeff i (S.ticket σ - 1) = 0) :
    σ (coeff n S.f) = coeff n S.f := by
  have e : σ (coeff n S.f) - coeff n S.f = 0 := by
    rw [mutation, coeff_mul]
    refine Finset.sum_eq_zero fun a ha => ?_
    have := Finset.mem_antidiagonal.mp ha
    rw [h _ (by omega), zero_mul]
  exact sub_eq_zero.mp e

lemma marker_turn {d : ℕ} (hs : Start (S.ticket σ - 1) d) {n : ℕ} (hd : d ≤ n) :
    ‖σ (coeff n S.f) - coeff n S.f‖ = ‖coeff n S.f‖ ^ (digit p m ^ d) := by
  rw [mutation, S.weight_mul hm ht ht0 (by rw [map_sub, S.ticket_fixed hσ, map_one]) hs hd]
  clear hs
  induction n generalizing d with
  | zero => obtain rfl := Nat.eq_zero_of_le_zero hd; simp
  | succ n ih =>
    cases d with
    | zero => simp
    | succ d => rw [Nat.succ_sub_succ_eq_sub, ih (by omega), pow_succ', pow_mul, S.weight hm ht ht0]

omit ht ht0 in
lemma ticket_split {x : F} (h : Readout t (S.ticket σ) x) :
    (x = 1 ∧ S.ticket σ = 1) ∨
    ∃ d, ‖x - 1‖ = ‖t‖ ^ d ∧ Start (S.ticket σ - 1) d := by
  by_cases h' : S.ticket σ = 1
  · left
    rw [h'] at h
    exact ⟨h.unique (read_one h.disk), h'⟩
  right
  obtain ⟨d, hd⟩ := start_some (sub_ne_zero.mpr h')
  exact ⟨d, start_norm hm
    (by rw [map_sub, S.ticket_fixed hσ, map_one]) hd (h.sub (read_one h.disk)), hd⟩

lemma marker_test {x : F} (h : Readout t (S.ticket σ) x) (n : ℕ) :
    σ (coeff n S.f) = coeff n S.f ↔ ‖x - 1‖ < ‖t‖ ^ n := by
  rcases S.ticket_split hm hσ h with ⟨rfl, he⟩|⟨d, e, hs⟩
  · rw [sub_self, norm_zero]
    exact iff_of_true (S.fixes_marker_of_silence (by simp [he])) (by positivity)
  rw [e]
  rcases lt_or_ge n d with hd|hd
  · exact iff_of_true (S.fixes_marker_of_silence (fun _ hi => hs.1 _ (hi.trans_lt hd)))
      (pow_lt_pow_right_of_lt_one₀ (by positivity) ht hd)
  refine iff_of_false ?_ (not_lt.mpr (pow_le_pow_of_le_one (norm_nonneg _) ht.le hd))
  apply sub_ne_zero.mp
  apply norm_ne_zero_iff.mp
  rw [S.marker_turn hm ht ht0 hσ hs hd]
  exact pow_ne_zero _ (norm_ne_zero_iff.mpr (S.coeff_ne hm ht ht0 _))

end Spool

end OAI.NumberTheory.BirchSwinnertonDyer.BSD.P3.Timepiece.Recognition.Tangent
