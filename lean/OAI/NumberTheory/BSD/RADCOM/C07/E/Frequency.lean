module

public import OAI.NumberTheory.BSD.RADCOM.C07.E.FrequencyTail
public import OAI.NumberTheory.BSD.RADCOM.C06.Label.SheetDefs
public import OAI.NumberTheory.BSD.RADCOM.C06.Label.Tail
import OAI.NumberTheory.BSD.RADCOM.C06.Label.Stable
import OAI.NumberTheory.BSD.RADCOM.C04.Slot.Rank
import OAI.NumberTheory.BSD.RADCOM.C04.Slot.Wt

/-!
# Frequency label

Extending the cutoff to all Borel masks.
-/

@[expose] public section

noncomputable section

namespace OAI.NumberTheory.BSD.RADCOM.Sheet.Table

open Ob MeasureTheory Set
open scoped RankedRing

variable {W : Coh} [W.Here] (F : W.C.RF)

/-- Log-frequency as a Borel observable. -/
def freq (B : Box) (w : ℝ) : Label (W.η.ob (F.S B w)).End ℝ :=
  Label.ofTail (F.freqTail B w)

namespace PeriodRF

variable {F} {P : GoodSet} (h : F.PeriodRF P)
include h

private theorem freq_spec (B : Box) (w) :
    (F.freq B w).law = Real.toNNReal (F.ρ * B.h) • volume.restrict B.carrier ∧
    ∀ t, (F.freq B w).event (Ioi t) = F.freqTail B w t := by
  unfold Band.carrier
  apply Label.spec_ofTail_of_law _ (h.freqTail_mul B w)

  · rw [measureReal_nnreal_smul_apply, Real.coe_toNNReal _ (mul_nonneg F.ρ_nonneg B.h_nonneg),
      measureReal_restrict_apply .univ, univ_inter, Real.volume_real_Ioo,
      max_eq_left (sub_nonneg.mpr B.lo_lt_hi.le), Hom.rr_one, ← Coh.r, h.rank_S,
      Box.mass, Band.ell, mul_assoc]
  · intro t
    rw [measureReal_nnreal_smul_apply, Real.coe_toNNReal _ (mul_nonneg F.ρ_nonneg B.h_nonneg),
      measureReal_restrict_apply measurableSet_Ioi, Ioi_inter_Ioo, Real.volume_real_Ioo,
      Hom.rr_eq, (h.freqSpec B w t).rank, max_comm t B.lo]

theorem freq_law (B : Box) (w) :
    (F.freq B w).law = Real.toNNReal (F.ρ * B.h) • volume.restrict B.carrier :=
  (h.freq_spec B w).1

theorem freq_proj_Ioi (B : Box) (w t) :
    (F.freq B w).proj (Ioi t) = (F.freqTail B w t).arr :=
  congrArg Hom.arr ((h.freq_spec B w).2 t)

attribute [local wt] Map.src_arr Map.tgt_arr
theorem freq_res (B A : Box) (w) :
    (F.freq B w).Intertwines (F.freq A w) (W.η.arr (F.res B A w)) := by
  apply Label.intertwines_of_generateFrom Label.gen_Ioi
    (by wt)
  rintro _ ⟨t,rfl⟩
  rw [h.freq_proj_Ioi, h.freq_proj_Ioi, h.freqTail_res]

theorem freq_rad (B : Box) (p u v) :
    (F.freq B u).Intertwines (F.freq B v) (W.η.arr ((F.slot B).rad p u v)) := by
  apply Label.intertwines_of_generateFrom Label.gen_Ioi (by wt)
  rintro _ ⟨t,rfl⟩
  rw [h.freq_proj_Ioi, h.freq_proj_Ioi, h.freqTail_rad]

end PeriodRF

end OAI.NumberTheory.BSD.RADCOM.Sheet.Table
