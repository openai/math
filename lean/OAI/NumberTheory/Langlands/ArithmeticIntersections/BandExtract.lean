module

import Mathlib.Analysis.SpecialFunctions.Trigonometric.DerivHyp

public import OAI.NumberTheory.Langlands.ArithmeticIntersections.First.RealizationInterval
public import OAI.NumberTheory.Langlands.ArithmeticIntersections.Price.BandShape

/-!
# Extracting the invariants

Use `Solution.read_rate` to read two rates directly from the heights,
then `Price.invariants_of_bandRate_eq`.
-/

public section

namespace OAI.NumberTheory.Langlands.ArithmeticIntersections.First.Band

variable {o : OrdFrame} {F : GField} {ι : Views F}
    {W : EN.World o.kit (FinPlace F)} {M : Cameras W}
    {b : Bin F} {m : o.Axes} {w : o.Width}

theorem Solution.read_rate {x} (s : Solution ι M b m w x) (hm : 0 < m.ρ) :
    Price.bandRate F b.ℓ = ((W.height x).toReal / (m.ρ * b.ω) - w.w) / b.h := by
  have h := b.h_pos
  have ho : 0 < b.ω := mul_pos h (sub_pos.mpr (Real.exp_lt_exp.mpr b.xy))
  rw [s.cost,price,EReal.toReal_coe,
    mul_div_cancel_left₀ _ (mul_pos hm ho).ne', add_sub_cancel_left,
    mul_div_cancel_left₀ _ h.ne']

end OAI.NumberTheory.Langlands.ArithmeticIntersections.First.Band

namespace OAI.NumberTheory.Langlands.ArithmeticIntersections.Price
open Filter Real
open scoped Topology

theorem bandArch_small (β : ℝ) :
    Tendsto (fun ℓ => bandArch β ℓ - log (1 / ℓ)) (𝓝[>] 0)
      (𝓝 (1 + log 2 - log (4 * π) - eulerMascheroniConstant)) := by
  have hz : Tendsto (fun x : ℝ => x / 2) (𝓝[>] 0) (𝓝 0) := by
    simpa using (tendsto_nhdsWithin_of_tendsto_nhds (@tendsto_id ℝ (𝓝 0))).div_const 2
  have hz' : Tendsto (fun x : ℝ => x / 2) (𝓝[>] 0) (𝓝[>] 0) :=
    tendsto_nhdsWithin_iff.mpr ⟨hz, by
      filter_upwards [self_mem_nhdsWithin] with t (ht : 0 < t)
      exact half_pos ht⟩
  have hs : Tendsto (fun z => sinh z / z) (𝓝[>] 0) (𝓝 1) := by
    simpa [div_eq_inv_mul] using (hasDerivAt_sinh 0).tendsto_slope_zero_right
  have hl : Tendsto (fun z => log (cosh z) / z) (𝓝[>] 0) (𝓝 0) := by
    simpa [div_eq_inv_mul] using
      ((hasDerivAt_cosh 0).log (by simp)).tendsto_slope_zero_right
  have hn := (((hl.comp hz').const_mul β).const_add 1).mul
    (((hasDerivAt_cosh _).continuousAt.tendsto.comp hz).div (hs.comp hz') one_ne_zero)
  have hf := (hn.sub ((hs.comp hz').log one_ne_zero)).add_const (log 2)
  have hm := ((hf.sub (hz.const_mul β)).sub_const (log (4 * π))).sub_const eulerMascheroniConstant
  simp only [mul_zero,add_zero,cosh_zero,div_one,mul_one,sub_zero,log_one] at hm
  apply hm.congr'
  filter_upwards [self_mem_nhdsWithin] with x (hx : 0 < x)
  dsimp [Function.comp, bandArch]
  have sn := sinh_pos_iff.mpr (half_pos hx)
  rw [log_div sn.ne' (half_pos hx).ne', log_div hx.ne' (by norm_num), one_div x, log_inv]
  field_simp
  ring

end OAI.NumberTheory.Langlands.ArithmeticIntersections.Price
