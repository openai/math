module

public import OAI.AlgebraicGeometry.FunctionFieldBSD.GlobalFunctionFields.Line

/-! # Interfaces for the global curve -/

@[expose] public section

open _root_.AlgebraicGeometry

namespace OAI.AlgebraicGeometry.FunctionFieldBSD

/-- Mapping to the line, étale over the torus; and existence of
points of arbitrarily high degree. -/
class BaseTools : Prop where
  belyi (B : Base) (U : B.X.Opens) (h : (U : Set B.X).Nonempty) :
    ∃ (f : BaseCover B (Line.B B.p)) (w : Window B)
      (g : OverCover f w (Line.win B.p)),
      Etale g.hom ∧ Set.range w.j ⊆ U
  high (B : Base) (U : B.X.Opens) (h : (U : Set B.X).Nonempty) (n : ℕ) :
    ∃ v : B.V, v.x ∈ U ∧ n < v.deg

end OAI.AlgebraicGeometry.FunctionFieldBSD
