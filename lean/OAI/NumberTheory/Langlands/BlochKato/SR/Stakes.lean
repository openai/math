module

public import Mathlib.Analysis.SpecialFunctions.Exp
import Mathlib.Analysis.Complex.ExponentialBounds

/-!
# A geometric stake schedule

Variant of Paper 9 SR §§21,32. One anchor prime tends to infinity;
there is no other-prime catalyst family (apart from the omitted-prime
prescriptions). The terminal stake index goes to infinity, but has
probability uniformly bounded below.
-/

@[expose] public section
noncomputable section

namespace OAI.NumberTheory.Langlands.BlochKato.SR

open Filter Finset

/-- Weight for stake at log radius 5·j. -/
def stakeW (C : ℝ) (j : ℕ) : ℝ := C * Real.exp (10 * j) / ((j:ℝ)+1)^2

/-- Schedule at an anchor prime. Indices run from 0 through K inclusive. -/
structure Stakes where
  C : ℝ
  P : ℝ
  d : ℝ
  K : ℕ
  cpos : 0 < C
  dpos : 0 < d
  k_le : 4 * stakeW C K ≤ d * P
  k_next : d * P < 4 * stakeW C (K+1)

namespace Stakes

variable (s : Stakes)

/-- Normalized mass of the stake option at j (when j ≤ K). -/
def π (j : ℕ) := stakeW s.C j / (s.d * s.P)

/-- Mass allocated to vacancy. -/
def vac := 1 - ∑ j ∈ range (s.K+1), s.π j

end Stakes

namespace stakeW

variable {C : ℝ}

theorem pos (hc : 0 < C) (j : ℕ) : 0 < stakeW C j := by
  unfold stakeW; positivity

@[simp] theorem zero (C : ℝ) : stakeW C 0 = C := by simp [stakeW]

private theorem succ (C : ℝ) (j : ℕ) :
    stakeW C (j+1) = stakeW C j * Real.exp 10 * (((j:ℝ)+1)/(j+2))^2 := by
  unfold stakeW
  push_cast
  rw [mul_add, mul_one, Real.exp_add, add_assoc]
  norm_num
  field_simp

theorem step_lower (hc : 0 < C) (j : ℕ) : 1000 * stakeW C j ≤ stakeW C (j+1) := by
  have hl : 4000 ≤ Real.exp 10 := by
    calc
      _ ≤ (2.7:ℝ)^10 := by norm_num
      _ ≤ (Real.exp 1)^10 := by gcongr; linarith [Real.exp_one_gt_d9]
      _ = _ := by rw [← Real.exp_nat_mul]; norm_num
  have ht := pos hc j
  rw [succ, mul_comm]
  calc
    _ = stakeW C j * 4000 * ((1:ℝ)/2)^2 := by ring
    _ ≤ _ := by
      gcongr ?_ * ?_ * ?_^2
      rw [div_le_div_iff₀ (by norm_num) (by positivity)]
      linarith [(Nat.cast_nonneg (α:=ℝ) j)]

theorem step_upper (hc : 0 < C) (j : ℕ) :
    stakeW C (j+1) ≤ stakeW C j * Real.exp 10 := by
  have ht := pos hc j
  rw [succ]
  apply mul_le_of_le_one_right (by positivity)
  exact pow_le_one₀ (by positivity) ((div_le_one (by positivity)).mpr (by linarith))

theorem mono (hc : 0 < C) : Monotone (stakeW C) :=
  monotone_nat_of_le_succ (by intro j; linarith [step_lower hc j,pos hc j])

theorem sum_le (hc : 0 < C) (k : ℕ) :
    ∑ j ∈ range (k+1), stakeW C j ≤ 2 * stakeW C k := by
  induction k with
  | zero => simp; linarith
  | succ k ih =>
    rw [Finset.sum_range_succ]
    linarith [step_lower hc k, pos hc k]

theorem tendsto (hc : 0 < C) : Tendsto (stakeW C) atTop atTop := by
  have h : Tendsto (fun j : ℕ => C * (j:ℝ)) atTop atTop :=
    tendsto_natCast_atTop_atTop.const_mul_atTop hc
  refine tendsto_atTop_mono (fun j => ?_) h
  change C * j ≤ _
  induction j with
  | zero => simpa using hc.le
  | succ j ih =>
    push_cast
    have h0 : C ≤ stakeW C j := by simpa using mono hc (Nat.zero_le j)
    linarith [step_lower hc j]

theorem error (hc : 0 < C) (m n : ℕ) :
    ∑ j ∈ Ico m n, stakeW C j * Real.exp (-10 * j) ≤ 2*C/((m:ℝ)+1) := by
  obtain h|h := le_total m n
  · let f (i : ℕ) := -(2*C/((i:ℝ)+1))
    apply le_trans (b := ∑ i ∈ Ico m n, (f (i+1)-f i))
    · apply Finset.sum_le_sum
      intro i _
      unfold stakeW f
      rw [neg_mul,Real.exp_neg]
      push_cast
      rw [add_assoc]
      norm_num
      field_simp
      linarith [Nat.cast_nonneg (α:=ℝ) i]
    · rw [Finset.sum_Ico_sub f h]
      unfold f; rw [neg_sub_neg]; exact sub_le_self _ (by positivity)
  · rw [Finset.Ico_eq_empty_of_le h,Finset.sum_empty]
    positivity

end stakeW


namespace Stakes
variable (s : Stakes)

theorem exists_of_large {C d P : ℝ} (hc : 0 < C) (hd : 0 < d) (hp : 4*C ≤ d*P) :
    ∃ s : Stakes, s.C = C ∧ s.P = P ∧ s.d = d := by
  obtain ⟨n,hn⟩ := ((stakeW.tendsto hc).eventually (eventually_gt_atTop (d*P/4))).exists
  change d*P/4 < stakeW C n at hn
  induction n with
  | zero =>
    simp only [stakeW.zero] at hn
    linarith
  | succ n ih =>
    obtain h|h := lt_or_ge (d*P/4) (stakeW C n)
    · exact ih h
    exact ⟨⟨C,P,d,n,hc,hd,by linarith,by linarith⟩,rfl,rfl,rfl⟩

theorem dP_pos : 0 < s.d * s.P :=
  lt_of_lt_of_le (mul_pos (by norm_num) (stakeW.pos s.cpos _)) s.k_le

theorem p_pos : 0 < s.P := pos_of_mul_pos_right s.dP_pos s.dpos.le

theorem π_pos (j : ℕ) : 0 < s.π j := div_pos (stakeW.pos s.cpos _) s.dP_pos

theorem charge (j : ℕ) : s.π j * (s.d*s.P) = stakeW s.C j := div_mul_cancel₀ _ s.dP_pos.ne'

theorem π_total : ∑ j ∈ range (s.K+1), s.π j ≤ 1/2 := by
  rw [← mul_le_mul_iff_left₀ s.dP_pos, Finset.sum_mul]
  simp only [s.charge]
  linarith [stakeW.sum_le s.cpos s.K,s.k_le]


theorem vac_ge : 1/2 ≤ s.vac := by unfold vac; linarith [s.π_total]

theorem terminal : 1 / (4 * Real.exp 10) ≤ s.π s.K := by
  unfold π
  rw [div_le_div_iff₀ (by positivity) s.dP_pos]
  linarith [stakeW.step_upper s.cpos s.K,s.k_next]

theorem active {j : ℕ} (h : 4 * stakeW s.C j ≤ s.d * s.P) : j ≤ s.K := by
  by_contra! hf
  linarith [stakeW.mono s.cpos hf,s.k_next]

end Stakes
end OAI.NumberTheory.Langlands.BlochKato.SR
