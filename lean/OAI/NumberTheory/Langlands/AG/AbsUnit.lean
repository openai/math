module

public import OAI.NumberTheory.Langlands.AG.AbsBox
public import OAI.NumberTheory.Langlands.AG.ChowFlat

/-!
# Boxes with point
-/

@[expose] public section

noncomputable section

open CategoryTheory CategoryTheory.Limits

namespace OAI.NumberTheory.Langlands.AG

open Space

variable {k : Type} [Field k] [ChowBM k] [Biv (Space k)] [Orientation k] [FlatBasic k]
variable {X Y Z : Space k} {a : Y ⟶ X}

lemma boxOp_unit (s : Rect a (toPt Y)) (α : AbsOp X) :
    boxOp s α (Op.unit (pt k)) = α.chain (flatOp a) := by
  rw [← flatOp_id]
  exact congrArg _ (flatOp_base (BSmooth.iso (𝟙 (pt k))).flat s.flip)

lemma boxOp_unit_chain (s : Rect a (toPt Y)) (α : AbsOp X)
    (hx : BRep (toPt X)) {f : Z ⟶ Y} {d} (hf : BFlat f d) :
    (boxOp s α (Op.unit (pt k))).chain (flatOp f) = α.chain (flatOp (f ≫ a)) := by
  have ha : BFlat a 0 := (BSmooth.iso (𝟙 (pt k))).flat.base s.flip
  rw [boxOp_unit, Op.chain_assoc _ _ _ hx ha.rep hf.rep rfl, flatOp_thenAs ha hf]

end OAI.NumberTheory.Langlands.AG
