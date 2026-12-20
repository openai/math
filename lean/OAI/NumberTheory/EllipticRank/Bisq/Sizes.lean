module
public import OAI.NumberTheory.EllipticRank.Oscillator.Clay.Knob

@[expose] public section
noncomputable section

namespace OAI.NumberTheory.RankCircuits.Ramp
open NSA Growth ScaleSeq Igneous Leaf Igneous.Radio
open scoped Rack
set_option synthInstance.maxSize 4096

variable (E : EC.Env)

namespace Kilnbits

scoped instance maskNe : Nonempty (MaskBits E) := by standardize; infer_instance
scoped instance maskFin : HFinite (MaskBits E) := by standardize; infer_instance

theorem chip_info : info (Chip E) ≺ Slack 687000000 := by
  have a : info (MaskBits E) = wordLength E * hlog 2 := by
    standardize
    simp [Nat.card_eq_fintype_card,Real.log_pow]
  have b : info (fixed Bool) = hlog 2 := by standardize; simp
  rw [Chip,DialKey,info_prod,info_prod,a,b]
  trop [hlog_two,wordLength_bound E,info_reel E]

theorem coat_info : info (Coat E) ≺ Slack 685000000 := by
  rw [Coat,info_array,info_array,fin_card,fin_card]
  change ((breaths:ℝˢ) * (((2^full:ℕˢ):ℝˢ) * _)) ≺ _
  rw [show (2^full:ℕˢ) = QN 1200000 from rfl]
  trop [chip_info E]

scoped instance : Testable (Chip E) :=
  info_testable (by trop [chip_info E])

scoped instance : Testable (Coat E) :=
  info_testable (by trop [coat_info E])
