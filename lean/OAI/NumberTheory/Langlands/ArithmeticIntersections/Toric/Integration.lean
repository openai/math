module

public import OAI.NumberTheory.Langlands.ArithmeticIntersections.Toric.Combine
public import OAI.NumberTheory.Langlands.ArithmeticIntersections.Toric.Finish.Stock.Move
public import OAI.NumberTheory.Langlands.ArithmeticIntersections.Toric.Unified
public import OAI.NumberTheory.Langlands.BaseAmbient
public import OAI.NumberTheory.Langlands.Base.TransportAPI
public import OAI.NumberTheory.Langlands.ArithmeticIntersections.Mixed.ColorAPI
import OAI.NumberTheory.Langlands.ArithmeticIntersections.Mixed.Hub.Foundation

/-!
# Final seams
-/

namespace OAI.NumberTheory.Langlands.ArithmeticIntersections.Toric

open ArithmeticGeometry.Langlands
open First Arith Mixed Deck

variable {B : Base}

lemma neutrals (p : Prepared B) (r : ℝ) (pos : 0 < r) :
    ∃ X : B.R.Bundle, X.Neutral ∧ X.rank = r := by
  let H : Hall := ⟨0,1,one_pos,r,pos⟩
  let q : Loc := ⟨1,r,0,0⟩
  obtain ⟨_,_,s,h⟩ := p H ⊥
  have v : H.Fits q := by
    refine ⟨fun _ _ => rfl,fun _ => le_rfl,?_,⟨le_rfl,pos.le,?_⟩⟩
    · intro i
      simp [q,H,Hall.cube]
    · simp [q,H]
  have w := h.works v
  exact ⟨_,w.neutral, by simpa [q] using w.rank⟩

section
variable [LimitSpecAPI] [HaveCanSpec] [Agg.API] [Agg.LocAPI]
    [HubTransferAPI] [Avg.HubAPI] [Base.HaveHome]

lemma assembled_aux [B.Valid] (p : Prepared B) : Assembled B := by
  obtain ⟨s,d⟩ := Base.exists_dense_home B Dance.U Dance.small
  exact aggregated s (neutrals p) p

end

public theorem core
    [LimitSpecAPI] [HaveCanSpec] [Agg.API] [Agg.LocAPI]
    [HubTransferAPI] [Avg.HubAPI] [Base.HaveHome]
    [OfferAPI] [BidAPI] [BoxBranchAPI] [ResonanceTheory]
    [WidthTheory] [ScoutTheory] [Pave.Theory]
    [Win.RoomAPI] [HaveGroupingKit]
    [ETape.MapTheory] [ETape.StructureAPI] [HaveTiltTrick] [ColorTheory] :
    Theorem := by
  refine of_pipeline ?_ (fun _ _ => assembled_aux) ?_
  · intro B _
    exact prepared (fun h => Hub.works_zero h)
  · intro B _ l T h
    have pg := B.palGood
    exact Finish.Stock.finish l T h (fun a => (h.spindle a).closes pg)

public theorem full [HaveGroupingKit] [HaveTiltTrick] [ColorTheory] [HaveCanSpec] [Price.ApertureTheory]
    (h : Theorem) (g : Jets.ExactGeometry) (p : Jets.Persistence) :
    Unified := by
  intro B _
  obtain ⟨s,r,v,j⟩ := h B
  have pg := B.palGood
  exact ⟨s,r,Loom.joint v j pg (fun a => (v.spindle a).closes pg) g p⟩

end OAI.NumberTheory.Langlands.ArithmeticIntersections.Toric
