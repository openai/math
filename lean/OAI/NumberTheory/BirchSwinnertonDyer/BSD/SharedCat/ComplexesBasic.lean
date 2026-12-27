module

public import Mathlib.Algebra.Homology.QuasiIso
public import Mathlib.Algebra.Homology.Embedding.CochainComplex
public import Mathlib.CategoryTheory.Category.Preorder

/-!
# Complexes toolkit: conventions

Use the standard `CochainComplex C ℤ` throughout, including complexes in nonnegative
degrees. Morphisms are strict cochain maps; diagrams of complexes are strict unless
otherwise noted. This file introduces zigzag relations.
-/

@[expose] public section

noncomputable section

namespace OAI.NumberTheory.BirchSwinnertonDyer

open CategoryTheory Limits

universe w w' v u

namespace BSD.SharedCat

variable (J : Type*) [Category* J] (C : Type u) [Category.{v} C]

/-- Strict diagrams of cochain complexes. -/
abbrev ChDiagram [HasZeroMorphisms C] := J ⥤ CochainComplex C ℤ

variable {J C} [Abelian C]

/-- Existence of a zigzag of quasi-isomorphisms of complexes. -/
inductive QRel : CochainComplex C ℤ → CochainComplex C ℤ → Prop
  | step {X Y} (f : X ⟶ Y) (hf : QuasiIso f) : QRel X Y
  | symm {X Y} : QRel X Y → QRel Y X
  | trans {X Y Z} : QRel X Y → QRel Y Z → QRel X Z

attribute [symm] QRel.symm
@[refl] lemma QRel.refl (X : CochainComplex C ℤ) : QRel X X := .step (𝟙 X) inferInstance
instance : Trans (QRel (C := C)) QRel QRel := ⟨QRel.trans⟩

lemma QRel.iso {X Y : CochainComplex C ℤ} (e : X ≅ Y) : QRel X Y := .step e.hom inferInstance

/-- Existence of a **natural** zigzag of quasi-isomorphisms. -/
inductive DQRel : ChDiagram J C → ChDiagram J C → Prop
  | step {X Y : ChDiagram J C} (f : X ⟶ Y) (hf : ∀ j, QuasiIso (f.app j)) : DQRel X Y
  | symm {X Y} : DQRel X Y → DQRel Y X
  | trans {X Y Z} : DQRel X Y → DQRel Y Z → DQRel X Z

attribute [symm] DQRel.symm
@[refl] lemma DQRel.refl (X : ChDiagram J C) : DQRel X X := .step (𝟙 X) (by intro; infer_instance)
instance : Trans (DQRel (C := C) (J := J)) DQRel DQRel := ⟨DQRel.trans⟩

lemma DQRel.iso {X Y : ChDiagram J C} (e : X ≅ Y) : DQRel X Y :=
  .step e.hom (by intro; infer_instance)

lemma DQRel.app {X Y : ChDiagram J C} (h : DQRel X Y) (j : J) :
    QRel (X.obj j) (Y.obj j) := by
  induction h with
  | step f hf => exact .step _ (hf j)
  | symm _ h => exact h.symm
  | trans _ _ h k => exact h.trans k

lemma DQRel.whisker {X Y : ChDiagram J C} (h : DQRel X Y)
    {I : Type*} [Category* I] (F : I ⥤ J) : DQRel (F ⋙ X) (F ⋙ Y) := by
  induction h with
  | step f hf => exact .step (Functor.whiskerLeft F f) (fun i => hf _)
  | symm _ h => exact h.symm
  | trans _ _ h k => exact h.trans k

end BSD.SharedCat

end OAI.NumberTheory.BirchSwinnertonDyer
