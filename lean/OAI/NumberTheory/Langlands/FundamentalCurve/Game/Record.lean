module

public import OAI.NumberTheory.Langlands.FundamentalCurve.GameBasic
public import OAI.NumberTheory.Langlands.FundamentalCurve.Shadow.Stage.Record

/-! The record system over contexts (`fc:topos:records`). -/

@[expose] public section

noncomputable section

namespace OAI.NumberTheory.Langlands.FundamentalCurve.Game

variable {G : Ground} {k : Type} [Field k] (g : Game G k)

/-- Chart diagram using leg substitutions with row placements as records. -/
@[implicit_reducible] def system : Record.System g.pool.κ (CommAlgCat.{0} k)ᵒᵖ (Context G.Z) where
  chart c := (g.stage c).recordChart
  map u := (g.subst u).recordMap
  map_id c := by rw [g.subst_id]; rfl
  comp u v := by rw [g.subst_comp]; exact Shadow.Stage.recordMap_comp _ _

end OAI.NumberTheory.Langlands.FundamentalCurve.Game
