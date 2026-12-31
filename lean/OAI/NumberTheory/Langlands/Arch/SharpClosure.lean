module

public import OAI.NumberTheory.Langlands.Arch.SharpWh.Sharp
import OAI.NumberTheory.Langlands.Arch.Spherical.Induce
import OAI.NumberTheory.Langlands.Arch.BridgeClosure
import OAI.RepresentationTheory.Langlands.CellClosure

/-!
# Sharp Whittaker decay (closure)
-/

namespace OAI.NumberTheory.Langlands.Arch

open RepresentationTheory.Langlands

open MGL Spherical

public theorem sharpWh : SharpWh := by
  constructor
  intro K _ _ _ _ _ n ι _ _ s π hu hr χ z b _ hz hχ
  have := hasArchCell
  have := whBridge
  apply WhBridge.decay
  intro c hc
  obtain ⟨C,hC,h⟩ := Xi_estimate (n:=n) (K:=K) (sub_pos.mpr hc)
  refine ⟨2*C, by positivity, fun a L x => ?_⟩
  have H := controlled s π hu hr χ z hz hχ
  refine (induced s H a L x).trans ?_
  apply mul_le_mul_of_nonneg_right _ (norm_nonneg _)
  apply mul_le_mul_of_nonneg_right _ (norm_nonneg _)
  calc
    _ ≤ 2 * ((C * (√(borelDelta a) * diagWeight a ^ (c-b))) * diagWeight a ^ b) := by
      have := diagWeight_pos a
      gcongr
      exact h a
    _ = 2 * C * majorant c a := by
      simp only [majorant, mul_assoc, ← Real.rpow_add (diagWeight_pos a), sub_add_cancel]

end OAI.NumberTheory.Langlands.Arch
