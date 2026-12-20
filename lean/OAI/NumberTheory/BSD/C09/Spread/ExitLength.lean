module
public import Mathlib.Order.Interval.Finset.Fin
public import Mathlib.Analysis.SpecificLimits.Basic
import Mathlib.Algebra.Order.Ring.Pow
import Mathlib.Algebra.BigOperators.Fin
import OAI.NumberTheory.RankCircuits.Cash

@[expose] public section
set_option autoImplicit false
noncomputable section

open Filter Topology

namespace OAI.NumberTheory.BSD.C09

variable {n : ℕ}

namespace SpreadExit

def frac (k : Fin (n+1)) : ℝ := k.val / (n : ℝ)
def p (r s : ℝ) : ℝ := 1 + s * (r-1)

end SpreadExit
open SpreadExit

/-- Exit length at the `k`th index among `n` copies (evaluated in *reverse* order). -/
def exitLength (a : ℕ) (r : ℝ) (k : Fin n) : ℝ :=
  (p r (frac k.succ) / p r (frac k.castSucc)) ^ a

variable {r r' : ℝ}

namespace SpreadExit

theorem count_pos (k : Fin n) : 0 < (n : ℝ) := by exact_mod_cast k.pos

theorem frac_mem (k : Fin (n+1)) : frac k ∈ Set.Icc (0 : ℝ) 1 := by
  have h : (k.val : ℝ) ≤ n := by exact_mod_cast Nat.le_of_lt_succ k.isLt
  have : 0 ≤ (k.val : ℝ) := Nat.cast_nonneg _
  constructor <;> cash unfold [frac]

theorem frac_zero : frac (0 : Fin (n+1)) = 0 := by simp [frac]

theorem frac_last (hn : 0 < n) : frac (Fin.last n) = 1 := by
  simp [frac, hn.ne']

theorem frac_succ (k : Fin n) :
    frac k.succ = frac k.castSucc + 1 / n := by simp [frac, add_div]

theorem p_pos (hr : 0 < r) {s} (hs : s ∈ Set.Icc (0 : ℝ) 1) :
    0 < p r s := by cash only [hr, hs.1, hs.2] unfold [p]

theorem ratio_eq (hr : 0 < r) (k : Fin n) :
    p r (frac k.succ) / p r (frac k.castSucc) =
      1 + (r-1)/(n*p r (frac k.castSucc)) := by
  have hp := p_pos hr (frac_mem k.castSucc)
  rw [frac_succ]
  have hn := count_pos k
  field_simp
  unfold p
  field_simp
  ring

theorem ratio_pos (hr : 0 < r) (k : Fin n) :
    0 < p r (frac k.succ) / p r (frac k.castSucc) :=
  div_pos (p_pos hr (frac_mem _)) (p_pos hr (frac_mem _))

end SpreadExit

theorem exitLength_pos (a : ℕ) (hr : 0 < r) (k : Fin n) :
    0 < exitLength a r k := pow_pos (ratio_pos hr k) _

@[simp]
theorem exitLength_one (a : ℕ) (k : Fin n) :
    exitLength a 1 k = 1 := by simp [exitLength, p]

theorem exitLength_mono (a : ℕ) (hr : 0 < r) (h : r ≤ r') (k : Fin n) :
    exitLength a r k ≤ exitLength a r' k := by
  refine pow_le_pow_left₀ (ratio_pos hr k).le ?_ _
  have hr' := hr.trans_le h
  rw [ratio_eq hr, ratio_eq hr']
  rw [add_le_add_iff_left, mul_comm (n:ℝ), mul_comm (n:ℝ),
    ← div_div, ← div_div,
    div_le_div_iff_of_pos_right (count_pos k),
    div_le_div_iff₀ (p_pos hr (frac_mem _)) (p_pos hr' (frac_mem _))]
  unfold p
  linarith

theorem exitLength_le_one (a : ℕ) (hr : 0 < r) (h : r ≤ 1) (k : Fin n) :
    exitLength a r k ≤ 1 := (exitLength_mono a hr h k).trans_eq (exitLength_one ..)

theorem exitLength_lower (a : ℕ) (hr : 0 < r) (k : Fin n) :
    1 + a*((r-1)/(n*p r (frac k.castSucc))) ≤ exitLength a r k := by
  have hp := ratio_pos hr k
  rw [ratio_eq hr] at hp
  rw [exitLength, ratio_eq hr]
  exact one_add_mul_le_pow (by linarith) _

private theorem prod_exitLength_aux (hn : 0 < n) (a : ℕ) (hr : 0 < r) (k : Fin (n+1)) :
    (∏ j : Fin n with k ≤ j.castSucc, exitLength a r j) = (r / p r (frac k))^a := by
  induction k using Fin.reverseInduction with
  | last =>
    have : ({j : Fin n | Fin.last n ≤ j.castSucc} : Finset (Fin n)) = (∅ : Finset (Fin n)) := by
      ext; simp [Fin.le_def]
    rw [this, frac_last hn]
    simp [p, hr.ne']
  | cast k ih =>
    have : ({j : Fin n | k.castSucc ≤ j.castSucc} : Finset (Fin n)) =
        insert k ({j : Fin n | k.succ ≤ j.castSucc} : Finset (Fin n)) := by
      ext; simp only [Finset.mem_filter, Finset.mem_univ, true_and, Finset.mem_insert]
      simp only [Fin.le_def, Fin.val_castSucc, Fin.val_succ]
      omega
    rw [this, Finset.prod_insert, ih, exitLength, ← mul_pow]
    · rw [mul_comm, div_mul_div_cancel₀ (p_pos hr (frac_mem _)).ne']
    · simp [Fin.le_def]

theorem prod_exitLength (hn : 0 < n) (a : ℕ) (hr : 0 < r) :
    ∏ k : Fin n, exitLength a r k = r^a := by
  simpa [p, frac_zero] using prod_exitLength_aux hn a hr 0

theorem prod_exitLength_Ioi (a : ℕ) (hr : 0 < r) (k : Fin n) :
    ∏ j ∈ Finset.Ioi k, exitLength a r j = (r / p r (frac k.succ))^a := by
  rw [← prod_exitLength_aux k.pos a hr]
  congr 1
  ext; simp only [Finset.mem_filter, Finset.mem_univ, true_and, Finset.mem_Ioi]
  rfl

private theorem tendsto_pow' (a : ℕ) (M : ℝ) :
    Tendsto (fun n : ℕ => ((1+M/n)^a-1)*n) atTop (𝓝 (a*M)) := by
  induction a with
  | zero => simp
  | succ a ih =>
    have h : Tendsto (fun n : ℕ => (1 + M/n)^a) atTop (𝓝 1) := by
      simpa using (((tendsto_const_div_atTop_nhds_zero_nat M).const_add 1).pow a)
    rw [Nat.cast_add, Nat.cast_one, add_mul]
    refine (ih.add (h.mul_const M)).congr' ?_
    filter_upwards [eventually_gt_atTop 0] with n hn
    rw [pow_succ]
    have : 0 < (n : ℝ) := by exact_mod_cast hn
    generalize (1 + M / n)^a = x
    field_simp; ring

theorem eventually_exitLength_le {a : ℕ} {M A : ℝ} (hM : (a : ℝ)*M < A) :
    ∀ᶠ n : ℕ in atTop, ∀ r, 0 < r → r ≤ M+1 → ∀ k : Fin n,
      exitLength a r k ≤ 1 + A/n := by
  filter_upwards [(tendsto_pow' a M).eventually_le_const hM] with n h r hr hrM k
  have hn := count_pos k
  refine le_trans (b := (1+M/n)^a) (pow_le_pow_left₀ (ratio_pos hr k).le ?_ _) ?_
  · rw [ratio_eq hr, add_le_add_iff_left, mul_comm (n:ℝ), ← div_div,
      div_le_div_iff_of_pos_right hn]
    apply le_trans (b := r-1) _ (by linarith)
    rw [div_le_iff₀ (p_pos hr (frac_mem _))]
    unfold p
    nlinarith [mul_nonneg (frac_mem k.castSucc).1 (sq_nonneg (r-1))]
  · cash only [hn, h]

namespace SpreadExit

def phase (r s : ℝ) : ℝ := s*r / p r s

theorem phase_mem (hr : 0 < r) {s} (hs : s ∈ Set.Icc (0:ℝ) 1) :
    phase r s ∈ Set.Icc (0:ℝ) 1 := by
  refine ⟨div_nonneg (mul_nonneg hs.1 hr.le) (p_pos hr hs).le, ?_⟩
  rw [phase, div_le_iff₀ (p_pos hr hs)]
  dsimp [p]
  linarith [hs.2]

def prob (r : ℝ) (k : Fin n) : ℝ :=
  r / (n * p r (frac k.castSucc) * p r (frac k.succ))

theorem prob_pos (hr : 0 < r) (k : Fin n) : 0 < prob r k :=
  div_pos hr (mul_pos (mul_pos (count_pos k) (p_pos hr (frac_mem _)))
    (p_pos hr (frac_mem _)))

theorem sum_prob (hn : 0 < n) (hr : 0 < r) :
    ∑ k : Fin n, prob r k = 1 := by
  let x := fun k : Fin (n+1) => phase r (frac k)
  have eqn (k : Fin n) : prob r k = x k.succ - x k.castSucc := by
    have h := count_pos k
    have h₀ := p_pos hr (frac_mem k.castSucc)
    have h₁ := p_pos hr (frac_mem k.succ)
    dsimp only [prob, x, phase]
    field_simp
    rw [frac_succ]
    dsimp [p]
    field_simp
    ring
  simp_rw [eqn, Finset.sum_sub_distrib]
  have hz : x 0 = 0 := by simp [x, phase, frac_zero]
  have hl : x (Fin.last n) = 1 := by simp [x, phase, frac_last hn, p, hr.ne']
  linarith [Fin.sum_univ_succ x, Fin.sum_univ_castSucc x]

theorem normalized (a : ℕ) (hr : 0 < r) (k : Fin n) :
    (∏ j ∈ Finset.Ioi k, exitLength a r j) / (prob r k * n) =
      (r / p r (frac k.succ))^a * (p r (frac k.castSucc) * p r (frac k.succ) / r) := by
  rw [prod_exitLength_Ioi a hr, prob]
  have h := count_pos k
  have h₀ := p_pos hr (frac_mem k.castSucc)
  have h₁ := p_pos hr (frac_mem k.succ)
  field_simp

end SpreadExit
end OAI.NumberTheory.BSD.C09
