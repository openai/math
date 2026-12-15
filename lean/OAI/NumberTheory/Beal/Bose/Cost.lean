module

public import Mathlib.Analysis.SpecialFunctions.Log.Basic
public import Mathlib.Algebra.Field.GeomSum

@[expose] public section

namespace OAI.NumberTheory.Beal
noncomputable section

open Real Filter Topology

/-- Geometric wire cost at distance (or positive part of displacement) `d`.
For score `s>0`. -/
def boseCost (d s : ℝ) : ℝ :=
  -(max d 0) * log (1 - exp (-s / max d 0))

variable {d d' s s' t : ℝ}

theorem boseCost_of_nonneg (hd : 0 ≤ d) (s : ℝ) :
    boseCost d s = -d * log (1 - exp (-s / d)) := by
  simp [boseCost, hd]

theorem boseCost_of_nonpos (hd : d ≤ 0) (s : ℝ) :
    boseCost d s = 0 := by
  simp [boseCost, hd]

@[simp] theorem boseCost_zero_left (s : ℝ) : boseCost 0 s = 0 :=
  boseCost_of_nonpos le_rfl _

private theorem aux (hd : 0 < d) (hs : 0 < s) : exp (-s / d) < 1 :=
  exp_lt_one_iff.mpr (div_neg_of_neg_of_pos (neg_neg_of_pos hs) hd)

private theorem charge_nonneg (hd : 0 < d) (hs : 0 < s) :
    0 ≤ -log (1 - exp (-s / d)) :=
  neg_nonneg.mpr (log_nonpos (sub_nonneg.mpr (aux hd hs).le) (sub_le_self _ (exp_pos _).le))

theorem boseCost_nonneg (d : ℝ) (hs : 0 < s) :
    0 ≤ boseCost d s := by
  rcases le_or_gt d 0 with hd | hd
  · simp [boseCost_of_nonpos hd]
  rw [boseCost_of_nonneg hd.le, neg_mul, ← mul_neg]
  exact mul_nonneg hd.le (charge_nonneg hd hs)

theorem boseCost_mono_left (hd : d ≤ d') (hs : 0 < s) :
    boseCost d s ≤ boseCost d' s := by
  rcases le_or_gt d 0 with hd0 | hd0
  · rw [boseCost_of_nonpos hd0]
    exact boseCost_nonneg _ hs
  have hd' : 0 < d' := hd0.trans_le hd
  rw [boseCost_of_nonneg hd0.le, boseCost_of_nonneg hd'.le]
  simp only [neg_mul, ← mul_neg]
  refine mul_le_mul hd (neg_le_neg (log_le_log (sub_pos.mpr (aux hd' hs)) ?_))
    (charge_nonneg hd0 hs) hd'.le
  have h := div_le_div_of_nonneg_left hs.le hd0 hd
  exact sub_le_sub_left (exp_le_exp.mpr (by simpa only [neg_div] using neg_le_neg h)) _

theorem boseCost_anti_right (d : ℝ) (hs : 0 < s) (h : s ≤ s') :
    boseCost d s' ≤ boseCost d s := by
  rcases le_or_gt d 0 with hd | hd
  · simp [boseCost_of_nonpos hd]
  rw [boseCost_of_nonneg hd.le, boseCost_of_nonneg hd.le]
  have hexp := exp_le_exp.mpr (div_le_div_of_nonneg_right (neg_le_neg h) hd.le)
  exact mul_le_mul_of_nonpos_left
    (log_le_log (sub_pos.mpr (aux hd hs)) (sub_le_sub_left hexp _)) (neg_nonpos.mpr hd.le)

theorem boseCost_scale (ht : 0 ≤ t) (d s : ℝ) :
    boseCost (t * d) (t * s) = t * boseCost d s := by
  rcases ht.eq_or_lt with h | h
  · simp [← h]
  rcases le_total d 0 with hd | hd
  · simp [boseCost_of_nonpos hd, boseCost_of_nonpos (mul_nonpos_of_nonneg_of_nonpos ht hd)]
  rw [boseCost_of_nonneg (mul_nonneg ht hd), boseCost_of_nonneg hd,
      ← mul_neg t d, ← mul_neg t s, mul_div_mul_left _ _ h.ne', mul_assoc]

theorem boseCost_tendsto_atTop (d : ℝ) : Tendsto (boseCost d) atTop (𝓝 0) := by
  rcases le_or_gt d 0 with hd | hd
  · exact tendsto_const_nhds.congr (fun s => (boseCost_of_nonpos hd s).symm)
  have h : Tendsto (fun s => exp (-s / d)) atTop (𝓝 0) :=
    tendsto_exp_atBot.comp (tendsto_neg_atTop_atBot.atBot_div_const hd)
  have h' := ((tendsto_const_nhds (x := (1 : ℝ))).sub h).log (by simp)
  unfold boseCost
  simpa [hd.le] using h'.const_mul (-d)

theorem tendsto_boseCost {X : Type*} {l : Filter X} {f g : X → ℝ}
    (hf : Tendsto f l (𝓝 d)) (hg : Tendsto g l (𝓝 s)) (hd : 0 < d) (hs : 0 < s) :
    Tendsto (fun x => boseCost (f x) (g x)) l (𝓝 (boseCost d s)) := by
  have hf' : Tendsto (fun x => max (f x) 0) l (𝓝 d) := by
    simpa [hd.le] using hf.max (tendsto_const_nhds (x := 0))
  rw [boseCost_of_nonneg hd.le]
  exact hf'.neg.mul ((tendsto_const_nhds.sub (hg.neg.div hf' hd.ne').rexp).log
    (sub_pos.mpr (aux hd hs)).ne')

open Finset

theorem boseCost_sub_nat (hd : 0 ≤ d) (hs : 0 < s) {n : ℕ} (hn : 0 < n) :
    boseCost d s - boseCost d (n * s) = d * log (∑ i ∈ range n, exp (-((i : ℝ) * s) / d)) := by
  rcases hd.eq_or_lt with h | h
  · simp [← h]
  have hn' : 0 < (n : ℝ) := by exact_mod_cast hn
  have hpow (i : ℕ) : exp (-((i : ℝ) * s) / d) = exp (-s / d) ^ i := by
    rw [← exp_nat_mul, ← mul_div_assoc, mul_neg]
  simp_rw [hpow]
  rw [geom_sum_eq (aux h hs).ne, ← neg_div_neg_eq, neg_sub, neg_sub, ← hpow,
      boseCost_of_nonneg hd, boseCost_of_nonneg hd]
  rw [log_div (sub_pos.mpr (aux h (mul_pos hn' hs))).ne' (sub_pos.mpr (aux h hs)).ne']
  ring

theorem geom_le_boseCost (hd : 0 ≤ d) (hs : 0 < s) (n : ℕ) :
    d * log (∑ i ∈ range n, exp (-((i : ℝ) * s) / d)) ≤ boseCost d s := by
  rcases n.eq_zero_or_pos with rfl | hn
  · simpa using boseCost_nonneg d hs
  rw [← boseCost_sub_nat hd hs hn]
  exact sub_le_self _ (boseCost_nonneg d (by positivity))

theorem boseCost_sub_nat_le (hd : 0 ≤ d) (hs : 0 < s) {n : ℕ} (hn : 0 < n) :
    boseCost d s - boseCost d (n * s) ≤ d * log n := by
  rw [boseCost_sub_nat hd hs hn]
  apply mul_le_mul_of_nonneg_left _ hd
  apply log_le_log
  · exact sum_pos (fun _ _ => exp_pos _) ⟨0, mem_range.mpr hn⟩
  · calc
      _ ≤ ∑ _ ∈ range n, (1 : ℝ) := by
        exact sum_le_sum fun i _ => exp_le_one_iff.mpr
          (div_nonpos_of_nonpos_of_nonneg (neg_nonpos.mpr (by positivity)) hd)
      _ = n := by simp

end
end OAI.NumberTheory.Beal
