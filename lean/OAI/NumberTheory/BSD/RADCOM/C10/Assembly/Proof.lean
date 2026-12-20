module
public import OAI.NumberTheory.BSD.RADCOM.C10.Assembly.Service
import OAI.NumberTheory.BSD.RADCOM.C10.Assembly.Response
import OAI.NumberTheory.BSD.RADCOM.Cat.Maps.TensorComp
import OAI.NumberTheory.BSD.RADCOM.Cat.Tensor.Reg

/-!
# Final parameter choice
-/

namespace OAI.NumberTheory.BSD.RADCOM.C10
open Variation

public theorem assembly (matcher : Matcher) : Assembly where
  request := by
    intro s _ _ _ _ _ _ _ _ hs G _ _ _ _ _ _ _ _ Φ _ _ _ _ _ gd h ε hε
    let b := (s.a : ℝ) / 55
    have hb : 0 < b := div_pos (by exact_mod_cast s.pos) (by norm_num)
    obtain ⟨d,hd,err⟩ := hs (min (ε * b ^ 2 / 2 ^ 18) ((ε * b) ^ 2)) (by positivity)
    obtain ⟨S,E,slots,nat,run,gate⟩ := h d.r
    let g : Gallery Φ := ⟨d,S,E,hd,slots,nat,run,gate.split⟩
    have low : b ≤ d.P.off := hd.off
    have off := hb.trans_le low
    refine ⟨Φ, inferInstance, inferInstance, inferInstance, inferInstance,
      inferInstance, inferInstance, g.backdrop, d.P, Real.sqrt (2 * d.budget), d.P.err,
      g.good, off, ?_, Real.sqrt_nonneg _, hd.laws.err_nonneg, ?_, ?_⟩
    · rw [div_le_iff₀ (by positivity), mul_comm _ d.P.err, ← le_div_iff₀ (by positivity)]
      rw [err]
      exact min_le_of_left_le (by gcongr)
    · rw [div_le_iff₀ off, Real.sqrt_le_iff]
      rw [err]
      exact ⟨by positivity, min_le_of_right_le (by gcongr)⟩
    · intro J Λ _ _ _ _ _ _ r _ A hA
      exact hA.response gate matcher off

end OAI.NumberTheory.BSD.RADCOM.C10
