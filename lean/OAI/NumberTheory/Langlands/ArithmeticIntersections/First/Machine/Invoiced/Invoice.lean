module

public import OAI.NumberTheory.Langlands.ArithmeticIntersections.Machine
public import OAI.NumberTheory.Langlands.ArithmeticIntersections.First.Case
public import OAI.NumberTheory.Langlands.PriceArchAPI
public import OAI.NumberTheory.Langlands.ArithmeticIntersections.Price.Cheap

import OAI.NumberTheory.Langlands.ArithmeticIntersections.Price.BandShape
import OAI.NumberTheory.Langlands.ArithmeticIntersections.First.Bin
import OAI.NumberTheory.Langlands.RootDiscrMono
import OAI.NumberTheory.Langlands.Profile.Mass

/-!
# Prices on first tapes

`Invoiced` records exact height and canonical mode spectrum at every
field on a given machine. It will be obtained by transfer from priced slots
at paired stages. This file derives the band formula and upper bound,
as in Paper 1 `price:band`.
-/

@[expose] public section

namespace OAI.NumberTheory.Langlands.ArithmeticIntersections.First.Machine

variable {o : OrdFrame} {T : PlaceTower}

open Price

/-- Prices on the first machine. -/
structure Invoiced (M : Machine o T) : Prop where
  spectrum (F : GField) : IsSpectrum (ramPrimes F) (frobLaw F)
  arch (F : GField) : ArchPrice F
  height (F : GField) (m : o.Axes) (W : o.Width) (f : Profile F.G)
    (hs : f.Step) (hw : f.mass < W.w) :
    M.h (M.slot F m W f) = ((m.r F * (W.w * f.moment + intercept F f) : ℝ) : EReal)
  full (F : GField) (m : o.Axes) (W : o.Width) (f : Profile F.G)
    (hs : f.Step) (hw : W.w ≤ f.mass) : M.h (M.slot F m W f) = 0

variable {M : Machine o T} {F : GField}

/-- Exact height on a colored interval (strict normalized mass fit). -/
lemma Invoiced.band (h : M.Invoiced) (m : o.Axes) (W : o.Width)
    (b : Bin F) (hw : b.profile.mass < W.w) :
    M.h (M.slot F m W b.profile) =
      ((m.ρ * b.ω * (W.w + b.h * bandRate F b.ℓ) : ℝ) : EReal) := by
  have hs : b.ℓ ≤ Real.log 2 := b.narrow.trans (by linarith [Real.log_two_gt_d9])
  have e : intercept F b.profile = b.profile.moment * b.h * bandRate F b.ℓ := by
    simpa only [Bin.profile, Bin.ℓ, add_sub_cancel] using (h.arch F).band b.x b.ℓ b.h b.g b.ℓ_pos hs b.h_pos.le
  rw [h.height F m W _ b.step hw, e, OrdFrame.Axes.r, ← b.moment]
  congr 1
  ring

/-- At an active bin. -/
lemma Invoiced.band_of_active (h : M.Invoiced) (m : o.Axes) (W : o.Width)
    (b : Bin F) (hw : b.h * Real.log 2 < W.w) :
    M.h (M.slot F m W b.profile) =
      ((m.ρ * b.ω * (W.w + b.h * bandRate F b.ℓ) : ℝ) : EReal) := by
  apply h.band
  calc
    _ ≤ b.μ := b.mass ▸ le_mul_of_one_le_left b.profile.mass_nonneg
      (by exact_mod_cast Module.finrank_pos (R := ℚ) (M := F))
    _ < _ := (mul_le_mul_of_nonneg_left
      (b.narrow.trans (by linarith [Real.log_two_gt_d9])) b.h_pos.le).trans_lt hw

/-- Uniform strip bound; valid also for the full slot. -/
lemma Invoiced.band_upper (h : M.Invoiced) (m : o.Axes) (W : o.Width) (b : Bin F) :
    M.h (M.slot F m W b.profile) ≤
      ((m.ρ * b.ω * (W.w + b.h * rate F b.ℓ) : ℝ) : EReal) := by
  have hr : 0 ≤ m.ρ * b.ω := mul_nonneg m.nonneg b.ω_pos.le
  have hb := b.h_pos.le
  have hl : b.ℓ ≤ 1 := b.narrow.trans (by norm_num)
  rcases lt_or_ge b.profile.mass W.w with hw|hw
  · rw [h.band m W b hw, EReal.coe_le_coe_iff]
    gcongr
    exact bandRate_upper F b.ℓ_pos hl
  · rw [h.full _ m W _ b.step hw, EReal.coe_nonneg]
    apply mul_nonneg hr
    apply add_nonneg W.nonneg
    apply mul_nonneg hb
    exact add_nonneg (div_nonneg (Real.log_nonneg (one_le_rootDiscr F)) (by norm_num))
      (mul_nonneg (by norm_num) (Real.log_nonneg ((le_div_iff₀ b.ℓ_pos).mpr (by linarith))))

end OAI.NumberTheory.Langlands.ArithmeticIntersections.First.Machine
