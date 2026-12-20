module

public import OAI.NumberTheory.BSD.Cat.Mat.Reindex

/-! Structural isomorphisms for finite powers. -/

@[expose] public section
noncomputable section

namespace OAI.NumberTheory.ShaFiniteness.Stage.Obj

variable {G : Stage} (X : G.Obj)

section
variable (ι : Type) [Unique ι]

abbrev copiesUnique : G.copies ι X ≅ₒ X :=
  piOne (fun _ => X)

lemma copiesUnique_apply (a) : X.copiesUnique ι a = a default := rfl

lemma copiesUnique_symm_apply (x) (i) :
    (X.copiesUnique ι).symm x i = x := by
  rw [Subsingleton.elim i default]
  exact (X.copiesUnique ι).apply_symm_apply x

end

variable (ι κ : Type) [Finite ι] [Finite κ]

abbrev copiesSum :
    G.copies (ι ⊕ κ) X ≅ₒ G.copies ι X ×ₒ G.copies κ X :=
  piSum (fun _ => X)

lemma copiesSum_apply (a) :
    X.copiesSum ι κ a = (fun i => a (.inl i), fun j => a (.inr j)) := rfl

lemma copiesSum_symm_inl (p) (i) :
    (X.copiesSum ι κ).symm p (.inl i) = p.1 i :=
  congrArg (fun q => q.1 i) ((X.copiesSum ι κ).apply_symm_apply p)

lemma copiesSum_symm_inr (p) (j) :
    (X.copiesSum ι κ).symm p (.inr j) = p.2 j :=
  congrArg (fun q => q.2 j) ((X.copiesSum ι κ).apply_symm_apply p)

abbrev copiesCurry :
    G.copies (ι × κ) X ≅ₒ G.copies ι (G.copies κ X) :=
  piProd (fun _ => X)

lemma copiesCurry_apply (a) (i j) :
    X.copiesCurry ι κ a i j = a (i,j) := rfl

lemma copiesCurry_symm_apply (a) (p) :
    (X.copiesCurry ι κ).symm a p = a p.1 p.2 :=
  congrArg (fun b => b p.1 p.2) ((X.copiesCurry ι κ).apply_symm_apply a)

end OAI.NumberTheory.ShaFiniteness.Stage.Obj
