module

public import OAI.NumberTheory.Langlands.DG.Hub

/-!
# Unpacking a binary pullback into a hub

Binary universal property at category level. Slice apart products and
change sources by equivalences.
-/

@[expose] public section

namespace OAI.NumberTheory.Langlands.DG.HubSlice

open CategoryTheory Category

variable {I : Type} {A B C D : Type} [Category.{0} A] [Category.{0} B]
    [Category.{0} C] [Category.{0} D]

structure Binary (f : A ⥤ C) (g : B ⥤ C) (p : D ⥤ A) (q : D ⥤ B)
    (r : ∀ X, f.obj (p.obj X) ≅ g.obj (q.obj X)) : Prop where
  natural {X Y} (h : X ⟶ Y) :
    f.map (p.map h) ≫ (r Y).hom = (r X).hom ≫ g.map (q.map h)
  essSurj {x y} (e : f.obj x ≅ g.obj y) :
    ∃ (X : D) (a : p.obj X ≅ x) (b : q.obj X ≅ y),
      f.map a.hom ≫ e.hom = (r X).hom ≫ g.map b.hom
  full {X Y} (a : p.obj X ⟶ p.obj Y) (b : q.obj X ⟶ q.obj Y)
    (comm : f.map a ≫ (r Y).hom = (r X).hom ≫ g.map b) :
    ∃ h : X ⟶ Y, p.map h = a ∧ q.map h = b
  iso {X Y} (h : X ⟶ Y) : IsIso (p.map h) → IsIso (q.map h) → IsIso h

variable {E : Type} {L M : I → Type}
    [Category.{0} E] [∀ i, Category.{0} (L i)] [∀ i, Category.{0} (M i)]

structure Prod (v : ∀ i, B ⥤ L i) : Prop where
  ess (y : ∀ i, L i) : ∃ b, ∀ i, Nonempty ((v i).obj b ≅ y i)
  bij (x y : B) : Function.Bijective (fun f : x ⟶ y => fun i => (v i).map f)

lemma Prod.pre {v : ∀ i, B ⥤ L i} (h : Prod v) (H : E ⥤ B) [H.IsEquivalence] :
    Prod (fun i => H ⋙ v i) where
  ess y := by
    obtain ⟨b,h⟩ := h.ess y
    exact ⟨_,fun i => ⟨(v i).mapIso (H.objObjPreimageIso b) ≪≫ (h i).some⟩⟩
  bij _ _ := (h.bij ..).comp ⟨H.map_injective, H.map_surjective⟩

lemma Prod.iso {v : ∀ i, B ⥤ L i} (h : Prod v) {x y} (f : x ⟶ y)
    (hf : ∀ i, IsIso ((v i).map f)) : IsIso f := by
  obtain ⟨g,e⟩ := (h.bij y x).surjective (fun i => inv ((v i).map f))
  have w i : (v i).map g = _ := congrFun e i
  exact ⟨⟨g,(h.bij ..).injective (funext fun i => by simp [w]),
    (h.bij ..).injective (funext fun i => by simp [w])⟩⟩

lemma Prod.reach {v : ∀ i, B ⥤ L i} (h : Prod v) {x y}
    (a : ∀ i, (v i).obj x ≅ (v i).obj y) :
    ∃ e : x ≅ y, ∀ i, (v i).map e.hom = (a i).hom := by
  obtain ⟨f,s⟩ := (h.bij x y).surjective (fun i => (a i).hom)
  have e i : (v i).map f = (a i).hom := congrFun s i
  have := h.iso f (fun i => by rw [e]; infer_instance)
  exact ⟨asIso f,e⟩

variable {f : A ⥤ C} {g : B ⥤ C}
    {F : ∀ i, E ⥤ M i} {G : ∀ i, L i ⥤ M i}
    {u : A ⥤ E} {v : ∀ i, B ⥤ L i} {w : ∀ i, C ⥤ M i}
    (α : ∀ i, u ⋙ F i ≅ f ⋙ w i)
    (β : ∀ i, v i ⋙ G i ≅ g ⋙ w i)

def transfer {x y} (i) (e : f.obj x ≅ g.obj y) :
    (F i).obj (u.obj x) ≅ (G i).obj ((v i).obj y) :=
  (α i).app x ≪≫ (w i).mapIso e ≪≫ (β i).symm.app y

private lemma transfer_square (hw : Prod w)
    {x y x' y'} (e : f.obj x ≅ g.obj y) (e' : f.obj x' ≅ g.obj y') (a b) :
    (∀ i, (F i).map (u.map a) ≫ (transfer α β i e').hom =
      (transfer α β i e).hom ≫ (G i).map ((v i).map b)) ↔
    (f.map a ≫ e'.hom = e.hom ≫ g.map b) := by
  rw [← (hw.bij ..).injective.eq_iff, funext_iff]
  apply forall_congr'
  intro i
  change (u ⋙ F i).map a ≫ (α i).hom.app _ ≫ (w i).map e'.hom ≫ (β i).inv.app _ =
    ((α i).hom.app _ ≫ (w i).map e.hom ≫ (β i).inv.app _) ≫ (v i ⋙ G i).map b ↔ _
  erw [NatTrans.naturality_assoc, assoc, cancel_epi, assoc,
    ← NatTrans.naturality, ← assoc, ← assoc ((w i).map e.hom), cancel_mono ((β i).inv.app y')]
  simp only [Functor.map_comp]
  rfl

private lemma transfer_surj (hw : Prod w)
    (x y) (k : ∀ i, (F i).obj (u.obj x) ≅ (G i).obj ((v i).obj y)) :
    ∃ e : f.obj x ≅ g.obj y, ∀ i, (transfer α β i e).hom = (k i).hom := by
  obtain ⟨e,s⟩ := hw.reach (x := f.obj x) (y := g.obj y)
    (fun i => (α i).symm.app _ ≪≫ k i ≪≫ (β i).app _)
  refine ⟨e,fun i => ?_⟩
  simp [transfer,s]


variable {p : D ⥤ A} {q : D ⥤ B} {r : ∀ X, f.obj (p.obj X) ≅ g.obj (q.obj X)}

theorem slice [u.IsEquivalence] (hv : Prod v) (hw : Prod w)
    (h : Binary f g p q r) :
    IsHub F G (p ⋙ u) (fun i => q ⋙ v i)
      (fun i X => transfer α β i (r X)) where
  natural i _ _ l := (transfer_square α β hw ..).mpr (h.natural l) i
  iso l a b := h.iso l (by
    have : IsIso (u.map (p.map l)) := a
    exact isIso_of_reflects_iso _ u) (hv.iso _ b)
  full a b s := by
    obtain ⟨a,rfl⟩ := u.map_surjective a
    obtain ⟨b,rfl⟩ := (hv.bij ..).surjective b
    obtain ⟨l,rfl,rfl⟩ := h.full a b ((transfer_square α β hw ..).mp s)
    exact ⟨l,rfl,fun _ => rfl⟩
  essSurj x y k := by
    let j := u.objObjPreimageIso x
    obtain ⟨b,vb⟩ := hv.ess y
    let l i := (vb i).some
    obtain ⟨e,s⟩ := transfer_surj α β hw _ _
      (fun i => (F i).mapIso j ≪≫ k i ≪≫ (G i).mapIso (l i).symm)
    obtain ⟨X,a,b,t⟩ := h.essSurj e
    refine ⟨X,u.mapIso a ≪≫ j, fun i => (v i).mapIso b ≪≫ l i, fun i => ?_⟩
    have z := (transfer_square α β hw ..).mpr t i
    rw [s] at z
    change _ ≫ (F i).map j.hom ≫ _ ≫ (G i).map (l i).inv = _ at z
    change (F i).map (u.map a.hom ≫ j.hom) ≫ (k i).hom =
      (transfer α β i (r X)).hom ≫ (G i).map ((v i).map b.hom ≫ (l i).hom)
    erw [
      Functor.map_comp,Functor.map_comp,← assoc (transfer ..).hom,← z,assoc,
      assoc,assoc,assoc,← Functor.map_comp (G i),Iso.inv_hom_id,
      (G i).map_id, comp_id]

end OAI.NumberTheory.Langlands.DG.HubSlice
