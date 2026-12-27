module

public import OAI.NumberTheory.BirchSwinnertonDyer.BSD.P2.TapeBox

/-!
# Bisecting a frequency band

Upgrade superadditive lower bounds using the left endpoint frequency
to lower bounds using the band frequency integral.
-/

@[expose] public noncomputable section

namespace OAI.NumberTheory.BirchSwinnertonDyer

open Real

namespace BSD.P2.FreqBox

variable (B : FreqBox)

def halfL : FreqBox where
  x := B.x
  y := (B.x + B.y) / 2
  h := B.h
  xy := by linarith only [B.xy]
  len_le := by linarith only [B.len_le]
  pos := B.pos

def halfR : FreqBox where
  x := (B.x + B.y) / 2
  y := B.y
  h := B.h
  xy := by linarith only [B.xy]
  len_le := by linarith only [B.len_le]
  pos := B.pos

@[simp] theorem halfL_x : B.halfL.x = B.x := rfl
@[simp] theorem halfL_y : B.halfL.y = (B.x + B.y) / 2 := rfl
@[simp] theorem halfR_x : B.halfR.x = (B.x + B.y) / 2 := rfl
@[simp] theorem halfR_y : B.halfR.y = B.y := rfl
@[simp] theorem halfL_h : B.halfL.h = B.h := rfl
@[simp] theorem halfR_h : B.halfR.h = B.h := rfl

@[simp] theorem halfL_len : B.halfL.len = B.len / 2 := by
  rw [len, len, halfL_x, halfL_y]; ring

@[simp] theorem halfR_len : B.halfR.len = B.len / 2 := by
  rw [len, len, halfR_x, halfR_y]; ring

theorem halfL_le : B.halfL ≤ B :=
  le_iff.mpr ⟨band_subset.mpr ⟨le_rfl, B.halfR.xy.le⟩, le_rfl⟩

theorem halfR_le : B.halfR ≤ B :=
  le_iff.mpr ⟨band_subset.mpr ⟨B.halfL.xy.le, le_rfl⟩, le_rfl⟩

theorem half_disjoint : Disjoint B.halfL.band B.halfR.band :=
  band_disjoint.mpr (.inl le_rfl)

theorem half_union : B.halfL.band ∪ B.halfR.band = B.band :=
  Set.Ico_union_Ico_eq_Ico B.halfL.xy.le B.halfR.xy.le

theorem half_μ_add : B.halfL.μ + B.halfR.μ = B.μ := by
  simp only [μ, halfL_h, halfR_h, halfL_len, halfR_len]; ring

theorem half_ν_add : B.halfL.ν + B.halfR.ν = B.ν := by
  unfold ν
  rw [halfL_h, halfR_h, ← mul_add, halfL_y, halfR_x, add_comm, sub_add_sub_cancel]; rfl

theorem trans_halfL (s : ℝ) : (B.trans s).halfL = B.halfL.trans s := by
  refine FreqBox.ext rfl ?_ rfl
  simp; ring

theorem trans_halfR (s : ℝ) : (B.trans s).halfR = B.halfR.trans s := by
  refine FreqBox.ext ?_ rfl rfl
  simp; ring

open Filter Topology

/-- Upgrade left-endpoint estimate by bisection. -/
theorem bisect_ν {c : ℝ} (hc : 0 ≤ c) (f : FreqBox → ℝ)
    (low : ∀ C ≤ B, C.h = B.h → C.μ * exp C.x * c ≤ f C)
    (add : ∀ C ≤ B, C.h = B.h → f C.halfL + f C.halfR ≤ f C) :
    B.ν * c ≤ f B := by
  have aux (n : ℕ) : ∀ C ≤ B, C.h = B.h →
      C.ν * c ≤ f C * exp (C.len / 2 ^ n) := by
    induction n with
    | zero =>
      intro C h eq
      rw [pow_zero, div_one]
      refine le_trans ?_ (mul_le_mul_of_nonneg_right (low C h eq) (exp_pos _).le)
      rw [mul_right_comm (_ * _), mul_assoc C.μ, ← exp_add, len, add_sub_cancel]
      exact mul_le_mul_of_nonneg_right C.ν_le_μ_mul_exp hc
    | succ n ih =>
      intro C h eq
      have H := add_le_add (ih C.halfL (C.halfL_le.trans h) eq)
        (ih C.halfR (C.halfR_le.trans h) eq)
      rw [← add_mul, half_ν_add, halfL_len, halfR_len, div_div, ← pow_succ', ← add_mul] at H
      exact H.trans (mul_le_mul_of_nonneg_right (add C h eq) (exp_pos _).le)
  have hh : Tendsto (fun n : ℕ => f B * exp (B.len / 2 ^ n)) atTop (𝓝 (f B)) := by
    simpa using (((tendsto_const_nhds (x := B.len)).div_atTop (tendsto_pow_atTop_atTop_of_one_lt
      (by norm_num : (1:ℝ)<2))).rexp.const_mul (f B))
  exact ge_of_tendsto' hh (fun n => aux n B le_rfl rfl)

end BSD.P2.FreqBox

end OAI.NumberTheory.BirchSwinnertonDyer
