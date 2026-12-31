module

public import OAI.NumberTheory.Langlands.Calibration.DyeAPI
public import OAI.NumberTheory.Langlands.LatticeModifications.Pair.Engine

/-! Sparks for incomplete lit prices with measured performance. -/

public section

namespace OAI.NumberTheory.Langlands.Calibration

open DG LatticeModifications.Pair

class FlashAPI (A : Ac.{0}) [Tensor A] [Abel A] [Measured A] : Prop where
  spark {C : DGCat.{0}} [Stable C] (e : Performance C A) {P : Price C.triCat}
      {w : C.triCat → ℝ} :
    Regular e.action →
    (∀ a, P.Factor P (fun x => e.action x a) (len A a)) →
    Lit e.action P → w ∈ dir e.action P → Bound P w (1/100) →
    Spark e.action P (fun X => (P.Z X).re + w X)

end OAI.NumberTheory.Langlands.Calibration
