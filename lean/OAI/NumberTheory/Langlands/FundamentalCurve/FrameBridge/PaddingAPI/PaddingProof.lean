module

public import OAI.NumberTheory.Langlands.FundamentalCurve.FrameBridge.PaddingAPI
public import OAI.NumberTheory.Langlands.FundamentalCurve.Spec.FrameAPI
public import OAI.NumberTheory.Langlands.ArithmeticIntersections.Arith.RelAPI
import OAI.NumberTheory.Langlands.FundamentalCurve.FrameBridge.PadConstant

/-! Closure step (fragment-local: requires upstream API classes). -/

public section
noncomputable section
namespace OAI.NumberTheory.Langlands.FundamentalCurve.FrameBridge

open ArithmeticIntersections Arith ED Spec
open scoped Ac


theorem PaddingAPI.of_frame [Division] [RelAPI] [FrameAPI] : PaddingAPI := by
  constructor
  intro G _ _ _ _ _ V _ _ _ _ _ q d _ _ M I U R _ L m ℓ tape l S _ s P p Q r F b v ε ρ ν D _ h fit
  constructor
  · intro hN
    have hp := inv_pos.mpr fit.rho_pos
    obtain ⟨N, hn, hr⟩ := hN _ hp
    obtain ⟨J, hv⟩ := exists_valid_rank p m v ⟨N, hn⟩ (hr.symm ▸ hp)
    have hv' : ValidRank p v J ρ⁻¹ := hr ▸ hv
    exact ⟨D.pad J, (mul_inv_cancel₀ fit.rho_pos.ne') ▸ fit.pad h hv'⟩
  · intro J hJ
    have hv : ValidRank p v J 1 := ⟨one_pos, hJ.twist, fun hz => hJ.moved hz⟩
    exact ⟨D.pad J, rfl, rfl, (mul_one ρ) ▸ fit.pad h hv⟩

end OAI.NumberTheory.Langlands.FundamentalCurve.FrameBridge
