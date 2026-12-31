module

public import OAI.NumberTheory.Langlands.TriAc
public import OAI.NumberTheory.Langlands.CompleteDef
public import OAI.NumberTheory.Langlands.BiproDefs
import OAI.NumberTheory.Langlands.AbelBipro

public section

noncomputable section

namespace OAI.NumberTheory.Langlands.ArithmeticShtukas.SSP
open CategoryTheory
open scoped Ac

/-! Cones of colored columns. -/

namespace Edge

variable {Λ : Type} [Finite Λ]

@[expose] def charge (A : TriCat.{0}) {X : A} {Y : Λ → A}
    (f : ∀ l, X ⟶ Y l) :=
  A.coneObj (bipro.lift (fun l => A.packMor (f l))).untri

private theorem gather {A B C : Ac.{0}} {X : A} {X' : B} {Y : Λ → A} {Y' : Λ → B}
    (F : AF A C) (G : AF B C)
    (f : ∀ l, Mor X (Y l)) (g : ∀ l, Mor X' (Y' l))
    (x : IsoA (F X) (G X')) (y : ∀ l, IsoA (F (Y l)) (G (Y' l)))
    (h : ∀ l, F.map (f l) ≫ₐ (y l).hom = x.hom ≫ₐ G.map (g l)) :
    ∃ e : IsoA (F (bipro Y)) (G (bipro Y')),
      F.map (bipro.lift f) ≫ₐ e.hom = x.hom ≫ₐ G.map (bipro.lift g) := by
  refine ⟨((F.biproIso _).trans (bipro.iso y)).trans (G.biproIso _).symm, ?_⟩
  rw [IsoA.trans_hom, IsoA.trans_hom, bipro.iso_hom, ← Mor.seq_assoc, ← Mor.seq_assoc,
    AF.biproIso_lift, bipro.lift_map]
  simp only [h]
  rw [← bipro.seq_lift, ← AF.biproIso_lift, IsoA.symm_hom]
  simp

theorem cone {A B C : TriCat.{0}} {X : A} {X' : B}
    {Y : Λ → A} {Y' : Λ → B}
    {F : A ⥤ C} {G : B ⥤ C} (a : A.Exact F) (b : B.Exact G)
    (f : ∀ l, X ⟶ Y l) (g : ∀ l, X' ⟶ Y' l)
    (x : F.obj X ≅ G.obj X') (y : ∀ l, F.obj (Y l) ≅ G.obj (Y' l))
    (h : ∀ l, F.map (f l) ≫ (y l).hom = x.hom ≫ G.map (g l)) :
    Nonempty (F.obj (charge A f) ≅ G.obj (charge B g)) := by
  let f₀ := fun l => A.packMor (f l)
  let g₀ := fun l => B.packMor (g l)
  obtain ⟨e, he⟩ := gather a.af b.af f₀ g₀
    ⟨x.hom, x.inv, x.hom_inv_id, x.inv_hom_id⟩
    (fun l => ⟨(y l).hom, (y l).inv, (y l).hom_inv_id, (y l).inv_hom_id⟩) h
  obtain ⟨u, t⟩ := A.coneObj_tri (bipro.lift f₀).untri
  obtain ⟨_, t'⟩ := B.coneObj_tri (bipro.lift g₀).untri
  let c : F.obj _ ≅ G.obj _ := e.untri
  obtain ⟨i, _⟩ := ((a t).of_iso (g' := c.inv ≫ F.map u)
    x c (Iso.refl _) he).cone_iso (b t')
  exact ⟨i⟩

theorem cast_column {D A B C : TriCat.{0}}
    {H : D ⥤ A} {F : A ⥤ C} {G : B ⥤ C} {L : D ⥤ C}
    (a : A.Exact F) (b : B.Exact G) (i : H ⋙ F ≅ L)
    {X} {Y : Λ → D} {X'} {Y' : Λ → B}
    (f : ∀ l, X ⟶ Y l) (g : ∀ l, X' ⟶ Y' l)
    (s : Λ → (H.obj X ⟶ H.obj X)) (r : Λ → (X' ⟶ X'))
    (x : L.obj X ≅ G.obj X') (y : ∀ l, L.obj (Y l) ≅ G.obj (Y' l))
    (h : ∀ l, L.map (f l) ≫ (y l).hom = x.hom ≫ G.map (g l))
    (hr : ∀ l, F.map (s l) ≫ i.hom.app X ≫ x.hom =
      (i.hom.app X ≫ x.hom) ≫ G.map (r l)) :
    Nonempty (F.obj (charge A (fun l => s l ≫ H.map (f l))) ≅
      G.obj (charge B (fun l => r l ≫ g l))) := by
  apply cone a b _ _ (i.app X ≪≫ x) (fun l => i.app _ ≪≫ y l)
  intro l
  have n : F.map (H.map (f l)) ≫ (i.app (Y l) ≪≫ y l).hom =
      (i.app X ≪≫ x).hom ≫ G.map (g l) := by
    erw [Iso.trans_hom, ← Category.assoc, i.hom.naturality, Category.assoc, h,
      ← Category.assoc]
    rfl
  erw [Functor.map_comp, Category.assoc, n, ← Category.assoc, hr l, Category.assoc,
    Functor.map_comp]
  rfl

end Edge

end OAI.NumberTheory.Langlands.ArithmeticShtukas.SSP
