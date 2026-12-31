module

public import OAI.NumberTheory.Langlands.AG.BranchGeometry
public import OAI.NumberTheory.Langlands.AG.GD.Trim

/-! # Equivariant ideals inside a branch -/

public section

namespace OAI.NumberTheory.Langlands.AG.GD

open _root_.CategoryTheory Space

class GlassAPI (k : Type) [Field k] : Prop where
  ideal {X E Z : Space k} (G : GD E)
      (chart : Charted E) (arr : Charted G.arr)
      (triv : ∃ R : CommAlgCat.{0} k, ∃ a : G.arr ⟶ Spec R, IsIso (prod.lift G.src a))
      {i : Z ⟶ E} {f : Z ⟶ X} {p : E ⟶ X}
      (env : IsEnvelope f i p) (base : PerfectQP X)
      {s : Set E.Pt} (sub : s ⊆ Set.range (ptMap i)) (cl : IsClosed s) (stab : G.Stable s) :
      ∃ J : QIdeal E, G.KeepsIdeal J ∧ J.FG ∧ J.vanishing = s

end OAI.NumberTheory.Langlands.AG.GD
