module

public import OAI.NumberTheory.Langlands.ArithmeticIntersections.Measurements.Directed.Curvature.Mask
public import OAI.NumberTheory.Langlands.ArithmeticIntersections.Measurements.Directed.Curvature.Scheme.Code
public import OAI.NumberTheory.Langlands.ArithmeticIntersections.Measurements.Directed.Curvature.Clock
import OAI.NumberTheory.Langlands.ArithmeticIntersections.Measurements.Directed.Curvature.Lookup

/-!
# Grouping masks into boundedly many bins

Here we bin by intervals of length `n` (clock parameter). The common tag size rounds up
to powers of `2^n`; the rounding and padding errors ultimately disappear in an auxiliary
large-tail limit.
-/

namespace OAI.NumberTheory.Langlands.ArithmeticIntersections.Measurements.Directed.Curvature

open Filter Real
open scoped Topology

noncomputable section

open Finset

private lemma round (L C : ℝ) (b : ℕ) (hb : b * L ≤ C) :
    ∃ k : ℕ, C ≤ b * L + k * log 2 ∧ b * L + k * log 2 ≤ C + log 2 := by
  have hl : 0 < log 2 := log_pos (by norm_num)
  let d := (C - b * L) / log 2
  have h : 0 ≤ d := div_nonneg (sub_nonneg.mpr hb) hl.le
  refine ⟨⌈d⌉₊, ?_, ?_⟩
  · linarith [(div_le_iff₀ hl).mp (Nat.le_ceil d)]
  · have := (le_div_iff₀ hl).mp
      (show (⌈d⌉₊ : ℝ) - 1 ≤ d from (sub_le_iff_le_add).mpr (Nat.ceil_lt_add_one h).le)
    linarith

section finite

variable {ι J : Type} {d : ι → Type} (g : RatGate d) (c : Scheme ℚ J) (n : ℕ)
  {L C : ℝ} (hn : 0 < n) (hL : 0 < L) (hw : c.weight (exp L) ≤ exp (n * C))

private def group (b : ℕ) : Finset c.idx :=
  univ.filter (fun i => (c.mask i).card / n = b)

include hn in
private lemma mask_bound {b : ℕ} {i} (hi : i ∈ group c n b) :
    b * n ≤ (c.mask i).card ∧ (c.mask i).card ≤ (b + 1) * n := by
  have he := (mem_filter.mp hi).2
  exact ⟨(Nat.le_div_iff_mul_le hn).mp he.ge,
    ((Nat.div_lt_iff_lt_mul hn).mp (by rw [he]; exact Nat.lt_succ_self _)).le⟩

include hn hL hw in
private lemma card_group {b k : ℕ} (hk : C ≤ b * L + k * log 2) :
    (group c n b).card ≤ 2 ^ (k * n) := by
  suffices ((group c n b).card : ℝ) * exp L ^ (b * n) ≤ (2 : ℝ) ^ (k * n) * exp L ^ (b * n) by
    exact_mod_cast le_of_mul_le_mul_right this (by positivity)
  calc
    _ = ∑ _i ∈ group c n b, exp L ^ (b * n) := by rw [sum_const, nsmul_eq_mul]
    _ ≤ ∑ i ∈ group c n b, exp L ^ (c.mask i).card := sum_le_sum fun _ hi =>
      pow_le_pow_right₀ (one_le_exp hL.le) (mask_bound c n hn hi).1
    _ ≤ c.weight (exp L) := sum_le_sum_of_subset_of_nonneg (subset_univ _) (by intros; positivity)
    _ ≤ exp (n * C) := hw
    _ ≤ exp (n * (b * L + k * log 2)) := by gcongr
    _ = _ := by
      conv => rhs; lhs; lhs; rw [← exp_log (by norm_num : (0 : ℝ) < 2)]
      rw [← exp_nat_mul, ← exp_nat_mul, ← exp_add]
      congr 1
      push_cast
      ring

include hn hL hw in
private lemma range_group (i : c.idx) :
    (c.mask i).card / n ≤ ⌊C / L⌋₊ := by
  have hi : i ∈ group c n ((c.mask i).card / n) := by simp [group]
  let b := (c.mask i).card / n
  have he : exp L ^ (b * n) ≤ exp (n * C) :=
    calc
      _ ≤ exp L ^ (c.mask i).card :=
        pow_le_pow_right₀ (one_le_exp hL.le) (mask_bound c n hn hi).1
      _ ≤ c.weight (exp L) :=
        single_le_sum (f := fun i => exp L ^ (c.mask i).card)
          (by intros; positivity) (mem_univ _)
      _ ≤ _ := hw
  rw [← exp_nat_mul, exp_le_exp, Nat.cast_mul, mul_comm (b : ℝ), mul_assoc] at he
  exact Nat.le_floor ((le_div_iff₀ hL).mpr (le_of_mul_le_mul_left he (by positivity)))

private def block (b : ℕ) : CellMat d J :=
  ∑ i ∈ group c n b, c.coeff i • masked g (c.mask i)

include hn hL hw in
private lemma sum_block :
    ∑ b ∈ range (⌊C / L⌋₊ + 1), block g c n b = c.mat (masked g) := by
  unfold block group
  exact sum_fiberwise_of_maps_to (fun i _ => mem_range.mpr
    (Nat.lt_succ_of_le (range_group c n hn hL hw i))) _

include hn hL hw in
private lemma bin_block [Finite ι] [Nonempty ι] [∀ i, Nonempty (d i)] [Finite J]
    [∀ i, Finite (d i)]
    (hg : involution g) {D : ℕ} (hd : ∀ i, Nat.card (d i) ≤ 2 ^ D)
    {S T : Type} [Finite S] [Finite T] {b k : ℕ}
    (hJ : Nat.card J = n ^ 2)
    (hS : Nat.card S = (b + 1) * n)
    (hT : Nat.card T = 2 ^ ((k + D * Nat.card ι) * n))
    (hk : C ≤ b * L + k * log 2) :
    Bin g S (Idle d (b + 1) n) T (block g c n b) := by
  let := Fintype.ofFinite ι
  let := Fintype.ofFinite J
  let := Fintype.ofFinite S
  let := Fintype.ofFinite T
  let (i : ι) := Fintype.ofFinite (d i)
  simp only [Nat.card_eq_fintype_card] at hS hT hJ hd
  rw [block, ← sum_attach]
  apply masks_bin hg (n := D * n) (m := fun i : group c n b => c.mask i)
  · intro i
    rw [hS]
    exact (mask_bound c n hn i.property).2
  · intro i j
    have hb := (mask_bound c n hn i.property).1
    rw [hJ, Fintype.card_fun, Fintype.card_fin, pow_mul]
    refine le_trans ?_ (Nat.mul_le_mul_right _ (Nat.pow_le_pow_left (hd j) n))
    rw [← pow_add]
    apply Nat.pow_le_pow_right Fintype.card_pos
    rw [add_mul, one_mul]
    omega
  · rw [Fintype.card_coe, hT, add_mul, pow_add,
      mul_right_comm D (Fintype.card ι) n, pow_mul (m := D * n)]
    exact Nat.mul_le_mul_right _ (card_group c n hn hL hw hk)

end finite

open scoped NNReal

variable {ι I : Type} {d : ι → Type} [Finite ι] [∀ i, Finite (d i)]
  {g : RatGate d} {l : Ultrafilter I} {n : I → ℕ}
  {J : I → Type} {S T : ℕ → I → Type} [∀ i, Finite (J i)]
  {small : ((i : I) → CellMat d (J i)) → ℝ → Prop}
  {v : ℝ≥0} {w e : ℝ} (H : ClockHyp g l n J S T small v w e)
include H

private lemma small_sum (s : Finset ℕ) {f : ℕ → (i : I) → CellMat d (J i)} {r : ℝ}
    (hs : ∀ b ∈ s, small (f b) r) :
    small (∑ b ∈ s, f b) r := by
  induction s using Finset.induction_on with
  | empty => rw [sum_empty]; exact H.zero r
  | insert b s hb ih =>
    rw [sum_insert hb]
    exact H.add (hs _ (mem_insert_self ..)) (ih fun a ha => hs _ (mem_insert_of_mem ha))

variable [Nonempty ι] [∀ i, Nonempty (d i)] [∀ b i, Finite (S b i)] [∀ k i, Finite (T k i)]

open ProbabilityTheory in
public lemma blocks_tail {c : (i : I) → Scheme ℚ (J i)} {L C u : ℝ}
    (hg : involution g) {D : ℕ} (hd : ∀ i, Nat.card (d i) ≤ 2 ^ D)
    (hL : 0 < L) (hC : 0 ≤ C)
    (hw : 0 < w) (he : e ≤ w * L)
    (hc : ∀ᶠ i in (l : Filter I), (c i).weight (exp L) ≤ exp (n i * C) ∧
      RankLE (powers g - (c i).mat (masked g)) u) :
    (gaussianReal 0 v).real (Set.Ioi (w * (C + L + (D * Nat.card ι + 1) * log 2))) ≤ u := by
  let f (b : ℕ) (i : I) := block g (c i) (n i) b
  have hn := H.tendsto.eventually (eventually_gt_atTop 0)
  refine H.tail _ _ _ (small_sum H (range (⌊C / L⌋₊ + 1)) (f := f) ?_) ?_
  · intro b hb
    have hb' : (b : ℝ) ≤ C / L :=
      (Nat.cast_le.mpr (Nat.le_of_lt_succ (mem_range.mp hb))).trans
        (Nat.floor_le (div_nonneg hC hL.le))
    obtain ⟨k, hk, hk'⟩ := round L C b ((le_div_iff₀ hL).mp hb')
    refine H.mono (H.stack (b + 1) (k + D * Nat.card ι) _ ?_) ?_
    · filter_upwards [hc, hn, H.card_J, H.card_S (b + 1), H.card_T (k + D * Nat.card ι)]
        with i hci hi hj hs ht
      exact bin_block g (c i) _ hi hL hci.1 hg hd hj hs ht hk
    · push_cast
      linarith only [mul_le_mul_of_nonneg_left he (show 0 ≤ (b : ℝ) + 1 by positivity),
        mul_le_mul_of_nonneg_left hk' hw.le]
  · filter_upwards [hc, hn] with i hci hi
    simp only [Finset.sum_apply, f, sum_block g (c i) _ hi hL hci.1]
    exact hci.2

end
end OAI.NumberTheory.Langlands.ArithmeticIntersections.Measurements.Directed.Curvature
