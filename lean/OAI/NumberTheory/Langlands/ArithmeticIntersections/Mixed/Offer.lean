module

public import OAI.NumberTheory.Langlands.BaseAmbient
public import OAI.NumberTheory.Langlands.ArithmeticIntersections.Mixed.Load
public import OAI.NumberTheory.Langlands.ArithmeticIntersections.Mixed.Static
public import OAI.NumberTheory.Langlands.ArithmeticIntersections.Mixed.DualSpindle
public import OAI.NumberTheory.Langlands.ArithmeticIntersections.First.OfferAPI.OfferAPI
import OAI.NumberTheory.Langlands.PlaceTowerComp

/-!
# Static spindle existence from offer and thread
-/

@[expose] public section

noncomputable section

namespace OAI.NumberTheory.Langlands.ArithmeticIntersections.Mixed

open Arith First

theorem haveSpindle
    [HaveCanSpec] [HaveGroupingKit] [Avg.HubAPI] [Agg.API] [HubTransferAPI] [Base.HaveHome]
    [WidthTheory] [ResonanceTheory] [OfferAPI] :
    HaveSpindle where
  exists_spindle B _ := by
    obtain ⟨T⟩ := (inferInstance : Nonempty PlaceTower)
    obtain ⟨o⟩ := (inferInstance : Nonempty OrdFrame)
    obtain ⟨M, h⟩ := OfferAPI.plan o T B
    apply staticAssembly T (offer_neutrals h)
    intro k n
    obtain ⟨x, hx⟩ := offer_foundation h k (show 0 < (n : ℝ) + 1 by positivity)
    exact ⟨x, hx.toRooted⟩

end OAI.NumberTheory.Langlands.ArithmeticIntersections.Mixed
