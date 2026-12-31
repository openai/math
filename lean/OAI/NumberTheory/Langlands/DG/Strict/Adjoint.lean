module

public import OAI.NumberTheory.Langlands.DG.DGReflect
public import OAI.NumberTheory.Langlands.DG.Underlying
public import OAI.NumberTheory.Langlands.DG.Tri
public import Mathlib.CategoryTheory.Adjunction.Basic
import OAI.NumberTheory.Langlands.DG.DGShrink
import OAI.NumberTheory.Langlands.DG.PostH
import OAI.NumberTheory.Langlands.DG.Exact
import OAI.NumberTheory.Langlands.TriCat.StableImage
@[expose] public section

noncomputable section

namespace OAI.NumberTheory.Langlands.DG

/-!
Homotopy-category adjoints to a strict functor locally enhance, hence are exact.
-/

open CategoryTheory

namespace Strict

variable {A : DGCat.{0}} {C : DGCat} {D : DGCat} (F : Strict C D)

theorem reflects_unit {L : D.Obj ⥤ C.Obj} (a : L ⊣ F.h) (X) :
    F.Reflects (a.unit.app X) :=
  fun Z => (a.homEquiv X Z).bijective

theorem coreflects_counit {R : D.Obj ⥤ C.Obj} (a : F.h ⊣ R) (X) :
    F.Coreflects (a.counit.app X) :=
  fun Z => (a.homEquiv Z X).symm.bijective

private theorem left_nat {L : D.Obj ⥤ C.Obj} (a : L ⊣ F.h)
    {X X' Y Y'} (h : Y = L.obj X) (h' : Y' = L.obj X')
    {u : X ⟶ F.obj Y} {u' : X' ⟶ F.obj Y'}
    (e : u ≍ a.unit.app X) (e' : u' ≍ a.unit.app X')
    {f : X ⟶ X'} {g : Y ⟶ Y'} (r : f ≫ u' = u ≫ F.h.map g) :
    g ≍ L.map f := by
  subst Y Y'
  rw [eq_of_heq e,eq_of_heq e'] at r
  exact heq_of_eq ((a.homEquiv X _).injective (r.symm.trans (a.unit.naturality f)))

private theorem right_nat {R : D.Obj ⥤ C.Obj} (a : F.h ⊣ R)
    {X X' Y Y'} (h : Y = R.obj X) (h' : Y' = R.obj X')
    {u : F.obj Y ⟶ X} {u' : F.obj Y' ⟶ X'}
    (e : u ≍ a.counit.app X) (e' : u' ≍ a.counit.app X')
    {f : X ⟶ X'} {g : Y ⟶ Y'} (r : F.h.map g ≫ u' = u ≫ f) :
    g ≍ R.map f := by
  subst Y Y'
  rw [eq_of_heq e,eq_of_heq e'] at r
  exact heq_of_eq ((a.homEquiv _ X').symm.injective (r.trans (a.counit.naturality f).symm))

variable [Stable C]

theorem lift_left {L : D.Obj ⥤ C.Obj} (a : L ⊣ F.h) (G : Enh A D) :
    ∃ (H : Enh A C) (η : G ⟶ (F.post A.bar).obj H),
      H.h = G.h ⋙ L ∧ ∀ i, atV η i ≍ a.unit.app (G.ob i) := by
  obtain ⟨H,η,e,k⟩ := F.exists_reflect G _ _ (fun i => F.reflects_unit a (G.ob i))
  refine ⟨H,η,Functor.hext (congrFun e) ?_,k⟩
  intro i j f
  have r := atV_nat η f
  rw [post_h_map] at r
  exact F.left_nat a (congrFun e _) (congrFun e _) (k i) (k j) r

theorem lift_right {R : D.Obj ⥤ C.Obj} (a : F.h ⊣ R) (G : Enh A D) :
    ∃ (H : Enh A C) (ε : (F.post A.bar).obj H ⟶ G),
      H.h = G.h ⋙ R ∧ ∀ i, atV ε i ≍ a.counit.app (G.ob i) := by
  obtain ⟨H,η,e,k⟩ := F.exists_coreflect G _ _ (fun i => F.coreflects_counit a (G.ob i))
  refine ⟨H,η,Functor.hext (congrFun e) ?_,k⟩
  intro i j f
  have r := atV_nat η f
  rw [post_h_map] at r
  exact F.right_nat a (congrFun e _) (congrFun e _) (k i) (k j) r

variable [Stable D]

theorem exact_local (L : D.Obj ⥤ C.Obj)
    (h : ∀ {A : DGCat.{0}} [Stable A] (G : Enh A D), ∃ H : Enh A C, H.h = G.h ⋙ L) :
    TriCat.Exact (C := D.triCat) (D := C.triCat) L := by
  intro X Y Z f g t
  let xs : Option Bool → D.Obj := fun
    | none => X
    | some true => Y
    | some false => Z
  obtain ⟨J,q,s,e⟩ := D.exists_small xs
  obtain ⟨x,ex⟩ : ∃ x, q x = X := e none
  obtain ⟨y,ey⟩ : ∃ y, q y = Y := e (some true)
  obtain ⟨z,ez⟩ : ∃ z, q z = Z := e (some false)
  subst X Y Z

  change (D.reindex q).Obj at x y z
  let G := D.reindexι q
  have := (D.reindex_qff q).full
  have := (D.reindex_qff q).faithful
  obtain ⟨f,rfl⟩ := G.h.map_surjective (X := x) (Y := y) f
  obtain ⟨g,rfl⟩ := G.h.map_surjective (X := y) (Y := z) g
  suffices e : TriCat.Exact (C := (D.reindex q).triCat) (D := C.triCat) (G.h ⋙ L) from
    e (G.exact.reflect_tri t)
  obtain ⟨H,w⟩ := h G.enh
  rw [← G.enh_h,← w]
  exact H.exact

theorem exact_left {L : D.Obj ⥤ C.Obj} (a : L ⊣ F.h) :
    TriCat.Exact (C := D.triCat) (D := C.triCat) L :=
  exact_local L fun G => (F.lift_left a G).imp (fun _ h => h.choose_spec.1)

theorem exact_right {R : D.Obj ⥤ C.Obj} (a : F.h ⊣ R) :
    TriCat.Exact (C := D.triCat) (D := C.triCat) R :=
  exact_local R fun G => (F.lift_right a G).imp (fun _ h => h.choose_spec.1)

end Strict
end OAI.NumberTheory.Langlands.DG
