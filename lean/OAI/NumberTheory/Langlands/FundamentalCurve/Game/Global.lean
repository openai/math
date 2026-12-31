module

public import OAI.NumberTheory.Langlands.FundamentalCurve.Game.Board
public import OAI.NumberTheory.Langlands.FundamentalCurve.Shadow.Stage.Rigid

@[expose] public section
noncomputable section

namespace OAI.NumberTheory.Langlands.FundamentalCurve.Game

open Sites Context CategoryTheory

variable {k : Type} [Field k] {G : Ground} (g : Game G k)

theorem stage_global {c} (h : (g.stage c).Rigid) (res sep) :
    ((g.curve res).stage sep c).Global := by
  refine Display.global_of_chart (g.board res sep c) (fun X => ⟨g.hit X⟩) h.nontrivial ?_
  intro a ha
  refine h.scalar a (fun r => ?_)
  have e := ha (g.boardRow r)
  rw [g.coeff_boardRow] at e
  exact e

end OAI.NumberTheory.Langlands.FundamentalCurve.Game
