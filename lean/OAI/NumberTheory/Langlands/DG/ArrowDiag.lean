module

public import OAI.NumberTheory.Langlands.DG.Graph.QuiverFull

/-!
# Arrow diagrams
-/

@[expose] public section

noncomputable section

namespace OAI.NumberTheory.Langlands.DG

open CategoryTheory

variable {D : DGCat} {A B : D.Obj}

def DGCat.Obj.arrZ (X : Diag arrow D) : D.Z (X.ob false) (X.ob true) :=
  X.armZ arrow.arrow_gen

/-- Arrow carried by an arrow diagram. -/
def DGCat.Obj.arr (X : Diag arrow D) : X.ob false ⟶ X.ob true :=
  X.arm arrow.arrow_gen

namespace arrow

/-- Reducible Boolean-dependent pair. -/
abbrev pair {P : Bool → Sort*} (l : P false) (r : P true) : ∀ i, P i :=
  Bool.rec l r

abbrev mkZ (f : D.Z A B) : Diag arrow D :=
  arrowGraph.ofZ (pair A B) (by rintro _ _ ⟨⟩; exact f)

abbrev mk (f : A ⟶ B) : Diag arrow D :=
  mkZ (D.zrep f)

@[simp] lemma mkZ_arrZ (f : D.Z A B) : (mkZ f).arrZ = f :=
  arrowGraph.ofZ_armZ _ _ ArrowEdge.gen

@[simp] lemma mkZ_arr (f : D.Z A B) : (mkZ f).arr = D.π f :=
  congrArg D.π (mkZ_arrZ f)

@[simp] lemma mk_arr (f : A ⟶ B) : (mk f).arr = f :=
  (mkZ_arr (D.zrep f)).trans (D.π_zrep f)

@[reassoc] lemma naturality {X Y : Diag arrow D} (f : X ⟶ Y) :
    X.arr ≫ atV f true = atV f false ≫ Y.arr :=
  atV_naturality f arrow_gen

lemma full (X Y : Diag arrow D) (a : X.ob false ⟶ Y.ob false)
    (b : X.ob true ⟶ Y.ob true) (h : X.arr ≫ b = a ≫ Y.arr) :
    ∃ f : X ⟶ Y, atV f false = a ∧ atV f true = b := by
  obtain ⟨f,hf⟩ := arrowGraph.full (X := X) (Y := Y) (pair a b)
    (by rintro _ _ ⟨⟩; exact h)
  exact ⟨f,hf false,hf true⟩

lemma isIso {X Y : Diag arrow D} {f : X ⟶ Y}
    (l : IsIso (atV f false)) (r : IsIso (atV f true)) : IsIso f :=
  arrowGraph.isIso (pair l r)

lemma full_iso (X Y : Diag arrow D) (a : X.ob false ≅ Y.ob false)
    (b : X.ob true ≅ Y.ob true) (h : X.arr ≫ b.hom = a.hom ≫ Y.arr) :
    ∃ f : X ≅ Y, atV f.hom false = a.hom ∧ atV f.hom true = b.hom := by
  obtain ⟨f,hf⟩ := arrowGraph.full_iso (X := X) (Y := Y) (pair a b)
    (by rintro _ _ ⟨⟩; exact h)
  exact ⟨f,hf false,hf true⟩

end arrow
end OAI.NumberTheory.Langlands.DG
