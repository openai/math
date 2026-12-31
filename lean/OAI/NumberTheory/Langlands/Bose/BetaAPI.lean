module

public import OAI.NumberTheory.Langlands.Bose.MaskSheet
public import OAI.NumberTheory.Langlands.PLBasic

/-! # Limit and integration for mask kernels -/

public section
namespace OAI.NumberTheory.Langlands.Bose

open _root_.MeasureTheory Filter Topology

class BetaAPI : Prop where
  le_liquid3 : ∀ {b}, 0 < b → beta b ≤ liquid3
  tendsto : ∀ {f : Space → ℝ}, Integrable f liquid3 →
    Tendsto (fun b => ∫ z, f z ∂(beta b)) atTop (𝓝 (∫ z, f z ∂liquid3))
  finite : ∀ {s}, s ∈ 𝓝 (0 : Space) → liquid3 sᶜ ≠ ⊤
  integrable_pl : ∀ {b}, 0 < b →
    ∀ {f : Space → ℝ}, IsPL f → f =ᶠ[𝓝 0] 0 → Integrable f (beta b)
  integrable_kernel : ∀ {b}, 0 < b →
    ∀ {m c}, (Mask.clip m c).Valid → Integrable (maskKernel m c) (beta b)

end OAI.NumberTheory.Langlands.Bose
