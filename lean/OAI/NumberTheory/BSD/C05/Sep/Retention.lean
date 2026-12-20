module

public import OAI.NumberTheory.BSD.C05.Sep.Bank
public import OAI.NumberTheory.BSD.C05.Sep.Scatter
public import OAI.NumberTheory.BSD.C05.Sep.Strata
public import OAI.NumberTheory.BSD.C05.Sep.Pooled

import OAI.NumberTheory.BSD.C05.Flags.Width
import OAI.NumberTheory.RankCircuits.Cash

@[expose] public section
noncomputable section

namespace OAI.NumberTheory.BSD.Sep.Retention

open HeckeWeil.AR ShaFiniteness Finset Strata
open scoped BigOperators

variable {L : Type*} [RankLat L] {S P : Type} [Fintype S] [Fintype P] [DecidableEq P]
  (b : Blocks L S) (σ : S → Equiv.Perm P)
  (n : ℕ)

def mean (z : F L) (t : Finset P) : ℝ :=
  𝔼 y : P → Row n, 𝔼 x, b.width z (partialSum σ y x t)

def clipped (B : ℝ) (z : F L) (t : Finset P) : ℝ :=
  𝔼 y : P → Row n, 𝔼 x, b.width z (cappedSum σ y x B t)

local notation "V" => total L

private lemma expect_size_sq {ι : Type} [Fintype ι] (w : ι → S → ℝ) (M : ℝ)
    (h : ∀ s, 𝔼 i, w i s ^ 2 ≤ M) :
    𝔼 i, size (b.flag (w i)) ^ 2 ≤ V * M := by
  simp only [b.size_flag_sq, expect_sum_comm, ← mul_expect]
  rw [← b.mass, sum_mul]
  gcongr with s
  · exact len_nonneg _
  · exact h s

private lemma two_product (a b : ℝ) {τ : ℝ} (h : 0 < τ) :
    2 * a * b ≤ a ^ 2 / τ + τ * b ^ 2 := by
  cash [sq_nonneg (a - τ * b)]

private lemma compare {ι κ : Type} [Fintype ι] [Nonempty ι] [Fintype κ] [Nonempty κ]
    (f g : ι → κ → ℝ) (w : ι → κ → S → ℝ) (a M : ℝ)
    {τ : ℝ} (h : 0 < τ)
    (hl : ∀ i j, |f i j - g i j| ≤ 2 * a * size (b.flag (w i j)))
    (hw : ∀ i s, 𝔼 j, w i j s ^ 2 ≤ M) :
    |(𝔼 i, 𝔼 j, f i j) - (𝔼 i, 𝔼 j, g i j)| ≤ a ^ 2 / τ + τ * (V * M) := by
  simp only [← expect_sub_distrib]
  refine (abs_expect_le ..).trans (expect_le univ_nonempty (fun i _ => ?_))
  refine (abs_expect_le ..).trans ?_
  refine (expect_le_expect (fun j _ => (hl i j).trans (two_product _ _ h))).trans ?_
  rw [expect_add_distrib, Fintype.expect_const, ← mul_expect]
  gcongr
  exact expect_size_sq b _ _ (hw i)

variable [Nonempty P] {n} {τ K B C : ℝ}

lemma mean_dist (hn : 0 < n) (hτ : 0 < τ) (z z' : F L) :
    |mean b σ n z univ - mean b σ n z' univ| ≤ dist z z' ^ 2 / τ + τ * V := by
  nth_rw 1 [← mul_one V]
  unfold mean
  refine compare b _ _ (fun y x => partialSum σ y x univ) _ _ hτ ?_ ?_
  · intros
    rw [mul_right_comm]
    apply b.abs_width_sub_left
  · exact fun y s => (full_sum_second σ y hn s).le

lemma clipping (hn : 0 < n) (hB : 0 < B) (hK : 0 < K)
    (z : F L) (hz : size z ^ 2 ≤ K ^ 2 * V) (t : Finset P) :
    |mean b σ n z t - clipped b σ n B z t| ≤ 4 * K / B * V := by
  unfold mean clipped
  refine (compare b _ _ (fun y x => partialSum σ y x t - cappedSum σ y x B t) (size z)
    (3/B^2) (mul_pos hK hB) (fun _ _ => b.abs_width_sub_right ..)
    (fun y s => clipping_second σ y hn hB t s)).trans ?_
  cash

variable {G H : Type} [Fintype G] [Fintype H] [Nonempty H] [DecidableEq G]
  (e : G × H ≃ P) (Z : Finset P → F L)

local notation "h" => (Fintype.card H : ℝ)
local notation "root" => Real.sqrt (Fintype.card P)

omit [Nonempty P] in
lemma sample_clipped (n : ℕ) (hB : 0 < B) (hC : 0 < C)
    (hdel : ∀ t, C / root * ∑ i ∈ t, d1 (Z t) (Z (t.erase i)) ≤ 2 * K ^ 2 * V) :
    (𝔼 ω, clipped b σ n B (Z (sample e ω)) univ) / h ≤
      (𝔼 ω, clipped b σ n B (Z (sample e ω)) (sample e ω)) + 8 * B * K ^ 2 / C * V := by
  let f t i := 𝔼 y : P → Row n, 𝔼 x,
    b.widthForm (Z t) (cappedSum σ y x B univ) (cappedInc σ y x B i)
  let cost t i := 2 * (B / root) * d1 (Z t) (Z (t.erase i))
  have hfull t : clipped b σ n B (Z t) univ = ∑ i, f t i := by
    simp only [f, ← expect_sum_comm, ← map_sum, cappedSum, b.widthForm_self, clipped]
  have hpart t : ∑ i ∈ t, f t i ≤ clipped b σ n B (Z t) t := by
    simp only [f, ← expect_sum_comm, ← map_sum, clipped]
    exact expect_le_expect fun _ _ => expect_le_expect fun _ _ => b.widthForm_le ..
  have hsub t i (_hi : i ∈ t) j : |f t j - f (t.erase i) j| ≤ cost t i := by
    simp only [f, ← expect_sub_distrib]
    refine (abs_expect_le ..).trans (expect_le univ_nonempty (fun y _ => ?_))
    refine (abs_expect_le ..).trans (expect_le univ_nonempty (fun x _ => ?_))
    exact b.abs_widthForm_sub_le _ _ _ _ (by positivity) (abs_cappedInc σ y x hB.le j)
  have hb (t) : ∑ i ∈ t, cost t i ≤ 4 * B * K ^ 2 / C * V := by
    simp only [cost, ← mul_sum]
    rw [mul_comm _ V, ← mul_div_assoc V, le_div_iff₀ hC]
    convert mul_le_mul_of_nonneg_left (hdel t) (show 0 ≤ 2 * B by positivity) using 1 <;> ring
  simp_rw [hfull]
  refine (leave_one e f cost _ hsub hb).trans (add_le_add ?_ ?_)
  · exact expect_le_expect fun _ _ => hpart _
  · exact le_of_eq (by ring)

lemma retain (hn : 0 < n) (hK : 0 < K) (hτ : 0 < τ)
    (hB : 0 < B) (hB' : 4 * K / B ≤ τ / h)
    (hC : 0 < C) (hC' : 8 * B * K ^ 2 / C ≤ τ / h)
    (z : F L) (hstart : 8 * τ * V ≤ mean b σ n z univ)
    (hnear : 𝔼 ω, dist z (Z (sample e ω)) ^ 2 ≤ τ ^ 2 * V)
    (hsize : ∀ t, size (Z t) ^ 2 ≤ K ^ 2 * V)
    (hdel : ∀ t, C / root * ∑ i ∈ t, d1 (Z t) (Z (t.erase i)) ≤ 2 * K ^ 2 * V) :
    ∃ t, τ / h * V ≤ mean b σ n (Z t) t := by
  have hv : 0 ≤ V := total_nonneg _
  have hh : (1 : ℝ) ≤ h := by exact_mod_cast Fintype.card_pos (α := H)
  have hc (t s) : |mean b σ n (Z t) s - clipped b σ n B (Z t) s| ≤ τ / h * V :=
    (clipping b σ hn hB hK _ (hsize t) s).trans (mul_le_mul_of_nonneg_right hB' hv)
  have hl (t) : 6 * τ * V - dist z (Z t)^2 / τ ≤ clipped b σ n B (Z t) univ := by
    cash only [hh, hv, hτ, hstart, hc t univ, mean_dist b σ hn hτ z (Z t)]
  have hfull : 5 * τ * V ≤ 𝔼 ω, clipped b σ n B (Z (sample e ω)) univ := by
    refine le_trans ?_ (expect_le_expect (fun ω _ => hl (sample e ω)))
    rw [expect_sub_distrib, Fintype.expect_const, ← expect_div]
    cash only [hnear, hτ]
  have hpart : 4 * τ / h * V ≤ 𝔼 ω, clipped b σ n B (Z (sample e ω)) (sample e ω) := by
    have he := mul_le_mul_of_nonneg_right hC' hv
    cash only [he, hfull, hh, sample_clipped b σ e Z n hB hC hdel]
  obtain ⟨ω, _, hw⟩ := exists_le_of_le_expect univ_nonempty hpart
  refine ⟨sample e ω, ?_⟩
  cash only [hc (sample e ω) (sample e ω), hw, hh, hv, hτ]

lemma full_lower {A : Type} [Fintype A] (R : Routing S P A)
    {m : ℕ} (ha : Fintype.card A = 2 ^ (8 * m)) (hn : 4 * (16 * m + 5) ≤ n)
    (z : F L) (u : ℝ) (hu : 0 ≤ u)
    (hlow : ∀ v : P × Fin n → S → ℝ,
      (∀ s, ∑ i, v i s ^ 2 ≤ 1) →
      (∀ s r, s ≠ r → 1 / 100 ≤ ∑ i, (v i s - v i r) ^ 2) →
      u ≤ 𝔼 x : P × Fin n → Bool, b.width z (∑ i, sign (x i) • v i)) :
    u / 2 ≤ mean b R.σ n z univ := by
  refine Scatter.lower_mean R ha hn hu (fun _ => expect_nonneg (fun _ _ => b.width_nonneg ..)) ?_
  intro y hy
  refine (hlow (direction R.σ y) (fun _ => (direction_norm _ _ (by omega) _).le)
    (fun _ _ ne => hy ne)).trans_eq ?_
  exact Fintype.expect_equiv (Equiv.curry ..) _ _
    (fun x => congrArg (b.width z) (full_sum_direction R.σ y x).symm)

omit [Nonempty P] in
lemma pooled_dil (hn : 0 < n) (z : F L) :
    b.pooled n σ (dil (Real.sqrt n) z) = n * mean b σ n z univ := by
  rw [b.pooled_eq, expect_sum_charge _ hn]
  simp only [b.width_dil _ _ (Real.sqrt_nonneg _),
    b.width_smul_of_nonneg _ _ (Real.sqrt_nonneg _), ← mul_assoc,
    Real.mul_self_sqrt (Nat.cast_nonneg _), ← mul_expect, mean]

omit [Nonempty P] in
lemma pooled_dil_exchange (hn : 0 < n) (z : F L) (t : Finset P) :
    n * mean b σ n z t / 2 ≤ b.pooled n (Bank.exchange σ t) (dil (Real.sqrt n) z) := by
  have hpos : 0 ≤ mean b σ n z t :=
    expect_nonneg (fun _ _ => expect_nonneg (fun _ _ => b.width_nonneg ..))
  have hx : Real.sqrt 2 * mean b σ n z t ≤ 2 * mean b (Bank.exchange σ t) n z univ :=
    Bank.full_width σ t _ n (b.width_add_le z)
      (fun _ => b.width_smul_of_nonneg _ _ (Real.sqrt_nonneg _))
  rw [pooled_dil _ _ hn]
  have hs : 1 ≤ Real.sqrt 2 := by cash
  rw [mul_div_assoc]
  gcongr
  cash

end OAI.NumberTheory.BSD.Sep.Retention
