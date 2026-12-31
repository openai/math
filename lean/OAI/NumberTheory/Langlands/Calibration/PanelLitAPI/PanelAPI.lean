module

public import OAI.NumberTheory.Langlands.Probe.PricingAPI
public import OAI.NumberTheory.Langlands.Price.Integral
public import OAI.NumberTheory.Langlands.DG.DGPlay
public import OAI.NumberTheory.Langlands.Calibration.Defs

/-!
# Lit prices on panels
-/

namespace OAI.NumberTheory.Langlands.Calibration

open DG Langlands.Probe

public class PanelLitAPI (A : Ac.{0}) [Tensor A] [Abel A] [Measured A] : Prop where
  panels {ι : Type} [Fintype ι] {d : ι → ℕ} {D : DGCat.{0}} [Stable D] (S : Play D A)
    {P : Price D.triCat} {V} :
    View d (tests ℚ d D) P V → P.IsIntegral → P.Complete → Lit S.action P →
      Regular (S.post (shape ℤ d)).action →
      ∀ {z}, z ∈ upper → Lit (S.post (shape ℚ d)).action (V z)

end OAI.NumberTheory.Langlands.Calibration
