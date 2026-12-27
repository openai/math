module

public import OAI.NumberTheory.BirchSwinnertonDyer.BSD.FullSha.StageBasic
public import OAI.NumberTheory.BirchSwinnertonDyer.BSD.Obs.BitSpace
public import Mathlib.Data.ZMod.Basic

/-! Marker scalar normalizations, and radial bit alphabet. -/

@[expose] public section
noncomputable section

namespace OAI.NumberTheory.BirchSwinnertonDyer.BSD.FullSha.Stage
open BSD.Obs
variable {k : Knob} (s : Stage k)

instance : BitSpace (ZMod s.r) := ⟨s.n, by
  rw [Nat.card_eq_fintype_card, ZMod.card]; exact s.r_eq⟩

/-- Scale readings to give a single digit unit variance. -/
def vol : ℝ := 1 / √(Real.log (s.r : ℝ))

/-- Marker half clipping radius. -/
def tint : ℝ := s.P ^ (0.25 : ℝ)

def tintMesh : ℝ := s.P ^ (-3000 : ℝ)

/-- Full marker vertical charge range. -/
def qWidth : ℝ := 5*s.tint

theorem vol_pos : 0 < s.vol := by
  unfold vol
  rw [s.log_r]
  positivity

theorem tint_pos : 0 < s.tint := by unfold tint; positivity

theorem tintMesh_pos : 0 < s.tintMesh := by unfold tintMesh; positivity

theorem qWidth_pos : 0 < s.qWidth := mul_pos (by norm_num) s.tint_pos

theorem one_lt_tint : 1 < s.tint :=
  Real.one_lt_rpow s.one_lt_P (by norm_num)

theorem tintMesh_lt_one : s.tintMesh < 1 :=
  Real.rpow_lt_one_of_one_lt_of_neg s.one_lt_P (by norm_num)

theorem tint_le_qWidth : s.tint ≤ s.qWidth := by
  unfold qWidth; linarith [s.tint_pos]

theorem vol_sq :
    s.vol ^ 2 = (k.u : ℝ)^3 / Real.log s.P := by
  rw [vol, s.log_r, div_pow, one_pow, Real.sq_sqrt (by positivity), one_div_div]

theorem vol_sq_mul_log_r : s.vol ^ 2 * Real.log (s.r : ℝ) = 1 := by
  rw [s.vol_sq, s.log_r]
  field_simp

theorem vol_sq_mul_log_P : s.vol ^ 2 * Real.log s.P = (k.u : ℝ)^3 := by
  rw [s.vol_sq, div_mul_cancel₀ _ s.log_P_pos.ne']

theorem vol_sq_mul_log_rpow (a : ℝ) :
    s.vol ^ 2 * Real.log (s.P ^ a) = (k.u : ℝ)^3 * a := by
  rw [Real.log_rpow s.P_pos, mul_comm a, ← mul_assoc, s.vol_sq_mul_log_P]

theorem vol_sq_mul_log_D :
    s.vol ^ 2 * Real.log (s.D : ℝ) = (k.u : ℝ)^7 := by
  rw [s.cast_D, s.vol_sq_mul_log_rpow]
  ring

theorem vol_sq_mul_log_le {b a : ℝ} (hb : 0 < b) (h : b ≤ s.P ^ a) :
    s.vol ^ 2 * Real.log b ≤ (k.u : ℝ)^3 * a := by
  rw [← s.vol_sq_mul_log_rpow]
  gcongr

end OAI.NumberTheory.BirchSwinnertonDyer.BSD.FullSha.Stage
