module

public import OAI.ArithmeticGeometry.FunctionField.LineBundles
public import OAI.NumberTheory.Transcendence.Geo.Proj.Defs

public section
namespace OAI.AlgebraicGeometry.FunctionFieldBSD.StatementComparison
open CategoryTheory _root_.AlgebraicGeometry

lemma isProjective {X S : Scheme.{0}} {f : X ⟶ S}
    (h : OAI.ArithmeticGeometry.FunctionField.Projective f) : IsProjective f := by
  constructor
  obtain ⟨ι, hι, h⟩ := h
  refine ⟨ι, hι, ?_⟩
  rw [PSpace.eq_proj]
  exact h

end OAI.AlgebraicGeometry.FunctionFieldBSD.StatementComparison
