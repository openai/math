module

public import OAI.NumberTheory.BirchSwinnertonDyer.BSD.P4.Snake.Bundle
public import OAI.NumberTheory.BirchSwinnertonDyer.BSD.SharedCat.Abelian

/-!
# Short exact sequences for further restriction
-/

@[expose] public section

noncomputable section

namespace OAI.NumberTheory.BirchSwinnertonDyer

open _root_.CategoryTheory CategoryTheory Limits BSD.SharedCat
open scoped Cut ZeroObject

namespace BSD.P4.Snake

variable {ι T C : Type*} [AddCommGroup T] [Preorder T] [IsOrderedAddMonoid T]
  [Category* C] [Abelian C] {S : Scene ι T}

lemma ses_inMul {X : T ⥤ C} {p : Cut T} (h : QSlot.Reg X p) :
    IsSES (inMul X p) (QSlot.π X [p]) :=
  .of_app fun t => h.ses_app' (x := t + -(p : T)) (y := t) (by simp) (by simp)

namespace Bundle

variable {F G : List (Edge ι)} {e : Edge ι} (X : Bundle S C)

lemma iso_res (h : S.Covers G F) (g : S.Covers F G) : IsIso (X.res h) :=
  ⟨X.res g, by simp, by simp⟩

lemma ses_tail (w : Forest (e :: F)) :
    IsSES (inMul (X.slot F) (S.cut e)) (X.res (G := e :: F) .tail) := by
  rw [res_tail']
  have h : QSlot.Reg (X.slot F) (S.cut e) :=
    (X.slot_regular (G := [e]) w).reg (by simp [Scene.cuts])
  exact ses_inMul h

lemma ses_one (w : Forest (e :: F))
    (h : S.Covers G (e :: F)) (g : S.Covers (e :: F) G) :
    IsSES (inMul (X.slot F) (S.cut e)) (X.res (h.trans .tail)) := by
  have := X.iso_res h g
  refine (X.ses_tail w).of_iso (.refl _) (.refl _) (asIso (X.res h)) (by simp) (by simp)

end Bundle
end BSD.P4.Snake

end OAI.NumberTheory.BirchSwinnertonDyer
