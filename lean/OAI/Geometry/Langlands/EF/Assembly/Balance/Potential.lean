module

public import OAI.Geometry.Langlands.EF.Assembly.Balance.Defs
import Mathlib.Analysis.SpecialFunctions.Log.Basic

/-!
# Logarithmic potential estimate
-/

noncomputable section
namespace OAI.Geometry.Langlands.EF.Assembly.Balance

open Finset

variable {I : Type} [Fintype I] (p : Balance I)

def delta (i : I) (s : Bool) : ℝ :=
  (p.solve i s).1 - ((p.solve i s).2 : ℝ)

def earlier (r : ℕ) := univ.filter (fun i => p.rank i < r)

def W (r k : ℕ) (s : Bool) : ℝ :=
  1 + ∑ i ∈ p.earlier r with p.key i = k, p.delta i s

def batch (r : ℕ) := univ.filter (fun i => p.rank i = r)

def mult (r k : ℕ) := ((p.batch r).filter fun i => p.key i = k).card

def toll (r k : ℕ) (s : Bool) : ℝ := p.fee p.solve r k s

set_option backward.isDefEq.respectTransparency.types false in
omit [Fintype I] in
lemma delta_eq (i : I) (s : Bool) :
    p.delta i s =
      if p.favor (p.rank i) = s then p.toll (p.rank i) (p.key i) s + 1
      else -p.toll (p.rank i) (p.key i) s := by
  unfold delta
  rw [p.solve_eq]
  simp only [rule, toll, favor]
  split <;> simp

lemma earlier_zero : p.earlier 0 = ∅ := by simp [earlier]

lemma sum_earlier_succ (r) (f : I → ℝ) :
    ∑ i ∈ p.earlier (r + 1), f i =
      ∑ i ∈ p.earlier r, f i + ∑ i ∈ p.batch r, f i := by
  simp only [earlier, batch, sum_filter, ← sum_add_distrib]
  refine sum_congr rfl fun i _ => ?_
  split_ifs <;> first | omega | simp

lemma W_zero (k s) : p.W 0 k s = 1 := by simp [W, p.earlier_zero]

lemma W_succ (r k s) :
    p.W (r+1) k s = p.W r k s +
      p.mult r k * if p.favor r = s then p.toll r k s + 1 else -p.toll r k s := by
  unfold W mult
  rw [sum_filter, p.sum_earlier_succ, ← sum_filter, ← sum_filter, ← add_assoc,
      ← nsmul_eq_mul, ← sum_const]
  congr 1
  refine sum_congr rfl fun i hi => ?_
  simp only [batch, mem_filter] at hi
  rw [p.delta_eq, hi.1.2, hi.2]

set_option backward.isDefEq.respectTransparency.types false in
lemma charge_cast (r s) :
    (p.charge p.solve r s : ℝ) = ∑ i ∈ p.batch r, p.toll (p.rank i) (p.key i) s := by
  simp only [charge, finsum_eq_sum_of_fintype, ← sum_filter, Nat.cast_sum, batch, toll]

lemma batch_delta (r) (s) :
    ∑ i ∈ p.batch r, p.delta i s =
      if p.favor r = s then p.charge p.solve r s + ((p.batch r).card : ℝ)
      else -(p.charge p.solve r s : ℝ) := by
  have hc : ((p.batch r).card : ℝ) = ∑ _i ∈ p.batch r, (1 : ℝ) := by simp
  rw [p.charge_cast, ← sum_neg_distrib, hc, ← sum_add_distrib]
  split <;> rename_i h <;> refine sum_congr rfl fun i hi => ?_ <;>
    rw [p.delta_eq, (mem_filter.mp hi).2] <;> simp [h]

lemma batch_le (r) :
    ∑ i ∈ p.batch r, ∑ s, p.delta i s ≤ (p.batch r).card := by
  rw [sum_comm, Fintype.sum_bool, p.batch_delta, p.batch_delta]
  by_cases h : p.charge p.solve r true ≤ p.charge p.solve r false
  · have hc : (p.charge p.solve r true : ℝ) ≤ _ := Nat.cast_le.mpr h
    simp only [favor, prefer, decide_eq_true h]
    simp; linarith
  · have hc : (p.charge p.solve r false : ℝ) < _ := Nat.cast_lt.mpr (not_le.mp h)
    simp only [favor, prefer, decide_eq_false h]
    simp; linarith

set_option backward.isDefEq.respectTransparency.types false in
lemma earlier_le (r) :
    ∑ i ∈ p.earlier r, ∑ s, p.delta i s ≤ ∑ _i ∈ p.earlier r, (1 : ℝ) := by
  induction r with
  | zero => simp [p.earlier_zero]
  | succ r ih =>
    rw [p.sum_earlier_succ, p.sum_earlier_succ]
    refine add_le_add ih ?_
    simpa using p.batch_le r

set_option backward.isDefEq.respectTransparency.types false in
lemma weight_eq {r k s} (h : 0 ≤ p.W r k s) :
    (p.weight p.solve r k s : ℝ) = p.W r k s := by
  have hW : p.W r k s =
      1 + (∑ i ∈ p.earlier r with p.key i = k, ((p.solve i s).1 : ℝ)) -
      (∑ i ∈ p.earlier r with p.key i = k, ((p.solve i s).2 : ℝ)) := by
    simp only [W, delta, sum_sub_distrib, add_sub_assoc]
  rw [hW] at h ⊢
  simp only [weight, earlier, finsum_eq_sum_of_fintype, ← sum_filter, filter_filter,
    and_comm (a := p.key _ = _)] at *
  rw [Nat.cast_sub]
  · push_cast; rfl
  · apply Nat.cast_le (α := ℝ) |>.mp
    push_cast
    exact sub_nonneg.mp h

structure Ready (B : ℕ) : Prop where
  pos : 0 < (p.M : ℝ)
  small : 2 * (B : ℝ) ≤ p.M
  mult_le : ∀ r k, (p.mult r k : ℝ) ≤ B

namespace Ready

variable {p : Balance I} {B : ℕ} (h : p.Ready B)
include h

lemma W_pos (r k s) : 0 < p.W r k s := by
  induction r with
  | zero => rw [p.W_zero]; exact zero_lt_one
  | succ r ih =>
    have ht : 0 ≤ p.toll r k s := Nat.cast_nonneg _
    have hlo : p.toll r k s * p.M ≤ p.W r k s := by
      rw [← p.weight_eq ih.le, toll, ← Nat.cast_mul, Nat.cast_le, fee]
      exact le_trans (Nat.mul_le_mul_right _ (min_le_left ..)) (Nat.div_mul_le_self ..)
    have hm : 2 * (p.mult r k : ℝ) ≤ p.M := by
      linarith only [h.small, h.mult_le r k]
    rw [p.W_succ]
    split
    · positivity
    · linarith only [mul_le_mul_of_nonneg_left hm ht, hlo, ih]

set_option backward.isDefEq.respectTransparency.types false in
lemma W_le (r k s) : p.W r k s ≤ cap I := by
  let K := insert k (univ.image p.key)
  have hk : k ∈ K := mem_insert_self ..
  have hK : ∀ i ∈ p.earlier r, p.key i ∈ K :=
    fun i _ => mem_insert_of_mem (mem_image_of_mem p.key (mem_univ i))
  have hK' : K.card ≤ Nat.card I + 1 := by
    apply (card_insert_le ..).trans
    gcongr; exact card_image_le.trans (by simp [Nat.card_eq_fintype_card])
  calc
    p.W r k s ≤ ∑ j ∈ K, p.W r j s :=
      single_le_sum (f := fun j => p.W r j s) (fun _ _ => (h.W_pos ..).le) hk
    _ ≤ ∑ s, ∑ j ∈ K, p.W r j s :=
      single_le_sum (f := fun s => ∑ j ∈ K, p.W r j s)
        (fun _ _ => sum_nonneg fun _ _ => (h.W_pos ..).le) (mem_univ s)
    _ = (∑ _s : Bool, ∑ _j ∈ K, (1 : ℝ)) + ∑ i ∈ p.earlier r, ∑ s, p.delta i s := by
      simp only [W, sum_add_distrib, sum_fiberwise_of_maps_to hK]
      congr 1; rw [sum_comm]
    _ ≤ _ := by
      have h1 : (K.card : ℝ) ≤ Nat.card I + 1 := by exact_mod_cast hK'
      have h2 : ((p.earlier r).card : ℝ) ≤ Nat.card I := by
        rw [Nat.cast_le, Nat.card_eq_fintype_card]
        exact card_le_univ _
      apply (add_le_add le_rfl (p.earlier_le r)).trans
      simp [cap]; rw [Nat.card_eq_fintype_card] at h1 h2; linarith

lemma toll_bounds (r k s) :
    p.toll r k s * p.M ≤ p.W r k s ∧
    p.W r k s ≤ (p.toll r k s + 1) * p.M := by
  have hcap := h.W_le r k s
  rw [← p.weight_eq (h.W_pos r k s).le] at hcap ⊢
  rw [Nat.cast_le] at hcap
  rw [toll, fee, min_eq_left ((Nat.div_le_self ..).trans hcap)]
  norm_cast
  have hm : 0 < p.M := Nat.cast_pos.mp h.pos
  exact ⟨Nat.div_mul_le_self .., (Nat.lt_mul_div_succ _ hm).le.trans_eq (mul_comm ..)⟩

omit h in
lemma log_gain {u v M y : ℝ} (hu : 0 < u) (hv : 0 < v) (hm : 0 < M)
    (hy : 0 ≤ M + 2 * y) (hstep : u * (M + y) ≤ v * M) :
    y * M - 2 * y^2 ≤ M^2 * (Real.log v - Real.log u) := by
  have hp : 0 < M + y := by linarith
  have hlog := Real.one_sub_inv_le_log_of_pos (div_pos hv hu)
  rw [inv_div, Real.log_div hv.ne' hu.ne'] at hlog
  have hdiv : u/v ≤ M/(M+y) := by
    rw [div_le_div_iff₀ hv hp, mul_comm M v]; exact hstep
  have hlow : y/(M+y) ≤ Real.log v - Real.log u := by
    apply le_trans _ hlog
    have : y/(M+y) + M/(M+y) = 1 := by rw [← add_div, add_comm y, div_self hp.ne']
    linarith
  apply le_trans _ (mul_le_mul_of_nonneg_left hlow (sq_nonneg M))
  rw [← mul_div_assoc, le_div_iff₀ hp]
  linarith only [mul_nonneg (sq_nonneg y) hy]

def score (p : Balance I) (B k : ℕ) (s : Bool) (i : I) : ℝ :=
  if p.key i = k then
    (if p.favor (p.rank i) = s then 2 * (p.M : ℝ) else 0) - (p.M + 2 * (B : ℝ))
  else 0

set_option backward.isDefEq.respectTransparency.types false in
lemma score_batch (r k s) :
    ∑ i ∈ p.batch r, score p B k s i ≤
      (p.M : ℝ)^2 * (Real.log (p.W (r+1) k s) - Real.log (p.W r k s)) := by
  let y : ℝ := if p.favor r = s then p.mult r k else -(p.mult r k : ℝ)
  have h0 : 0 ≤ (p.mult r k : ℝ) := Nat.cast_nonneg _
  have hy : 0 ≤ (p.M : ℝ) + 2 * y := by
    unfold y; split <;> linarith only [h0, h.small, h.mult_le r k]
  have hs : p.W r k s * (p.M + y) ≤ p.W (r+1) k s * p.M := by
    obtain ⟨hl, hu⟩ := h.toll_bounds r k s
    rw [p.W_succ]
    unfold y; split
    · linarith only [mul_le_mul_of_nonneg_left hu h0]
    · linarith only [mul_le_mul_of_nonneg_left hl h0]
  apply le_trans _ (log_gain (h.W_pos ..) (h.W_pos ..) h.pos hy hs)
  simp only [score, ← sum_filter]

  calc
    _ = (p.mult r k : ℝ) *
        ((if p.favor r = s then 2 * (p.M : ℝ) else 0) - (p.M + 2 * (B : ℝ))) := by
      rw [mult, ← nsmul_eq_mul, ← sum_const]
      refine sum_congr rfl fun i hi => ?_
      rw [(mem_filter.mp (mem_filter.mp hi).1).2]
    _ ≤ _ := by
      unfold y; split <;> linarith only [mul_le_mul_of_nonneg_left (h.mult_le r k) h0]

lemma score_le (k s) (u : ℕ) (hu : cap I ≤ 2^u) :
    ∑ i, score p B k s i ≤ (p.M : ℝ)^2 * u := by
  have aux r : ∑ i ∈ p.earlier r, score p B k s i ≤
      (p.M : ℝ)^2 * Real.log (p.W r k s) := by
    induction r with
    | zero => simp [p.earlier_zero, p.W_zero]
    | succ r ih =>
      rw [p.sum_earlier_succ]
      linarith only [ih, h.score_batch r k s]
  let r := univ.sup p.rank + 1
  have hr : p.earlier r = univ :=
    filter_true_of_mem (fun _ hi => Nat.lt_succ_of_le (le_sup hi))
  rw [← hr]
  apply (aux r).trans
  gcongr
  have hc : (cap I : ℝ) ≤ 2^u := by exact_mod_cast hu
  apply (Real.log_le_log (h.W_pos ..) ((h.W_le ..).trans hc)).trans
  rw [Real.log_pow]
  nlinarith [Real.log_le_sub_one_of_pos (show (0:ℝ)<2 by norm_num), Nat.cast_nonneg (α := ℝ) u]

end Ready

set_option backward.isDefEq.respectTransparency.types false in
/-- Binary balance: if each rank has at most B events and u bits cover
4(card I + 1), then for each key of population z and side chosen by x
of those events, 2x ≤ z + Mu + 2Bz/M. -/
public theorem balance {B u : ℕ}
    (hM : 0 < p.M) (hsmall : 2 * B ≤ p.M) (hu : cap I ≤ 2^u)
    (hbatch : ∀ r, #{i | p.rank i = r} ≤ B)
    (k : ℕ) (s : Bool) :
    #{i | p.key i = k ∧ p.favor (p.rank i) = s} * (2 * p.M) ≤
      p.M^2 * u + #{i | p.key i = k} * (p.M + 2 * B) := by
  have h : p.Ready B := by
    refine ⟨by positivity, by exact_mod_cast hsmall, fun r k => ?_⟩
    rw [Nat.cast_le]
    exact le_trans (card_filter_le ..) (hbatch r)
  have hs := h.score_le k s u hu
  simp only [Ready.score, ← sum_filter, sum_sub_distrib, filter_filter, sum_const,
    nsmul_eq_mul, sub_le_iff_le_add] at hs
  exact_mod_cast hs

end OAI.Geometry.Langlands.EF.Assembly.Balance
