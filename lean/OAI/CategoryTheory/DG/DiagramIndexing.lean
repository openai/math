import OAI.CategoryTheory.DG.ModuleDiagram

/-!
Active arrows and complementary projections realize algebra and module diagrams inside a split
diagram.
-/

namespace OAI.CategoryTheory.DG

noncomputable section

set_option backward.isDefEq.respectTransparency false

open VertexString
open _root_.CategoryTheory hiding Arrow
open Category MonoidalCategory

universe v v' v'' u u' u''

variable {V W : Type} {J : Type u} [Category.{v} J] [HasProjections J]
  {K : Type u'} [Category.{v'} K] [HasProjections K]
  {C : Type u''} [Category.{v''} C] [MonoidalCategory C] [SymmetricCategory C]

structure AlgebraDiagram.Indexing (V : Type) (J : Type u) [Category.{v} J] [HasProjections J] where
  obj (x : VertexString V) : J
  map {x y} (f : ActiveMap false x y) : obj x ⟶ obj y
  active {x y} (f : ActiveMap false x y) : Active (map f)
  map_id (x) : map (.id x) = 𝟙 _
  map_comp {x y z} (f : ActiveMap false x y) (g : ActiveMap false y z) :
    map (f.comp g) = map f ≫ map g
  blank (v) : IsEmpty (Slot (obj (one v)))

  fst {x l r} (p : CutAt x l r) : obj x ⟶ obj l
  snd {x l r} (p : CutAt x l r) : obj x ⟶ obj r
  cuts {x l r} (p : CutAt x l r) : Cuts (fst p) (snd p)
  nat {x y l r l' r'} {p : CutAt x l r} {q : CutAt y l' r'}
      {f : ActiveMap false x y} {g : ActiveMap false l l'} {h : ActiveMap false r r'}
      (e : p.Fits q f g h) :
    map f ≫ fst q = fst p ≫ map g ∧
    map f ≫ snd q = snd p ≫ map h
  coassoc {x ab a b c bc} (p : CutAt x ab c) (q : CutAt ab a b)
      (r : CutAt x a bc) (s : CutAt bc b c) :
    fst p ≫ fst q = fst r ∧
    fst p ≫ snd q = snd r ≫ fst s ∧
    snd r ≫ snd s = snd p
  start (x) : snd (.start x) = 𝟙 _
  finish (x) : fst (.finish x) = 𝟙 _

structure ModuleDiagram.Indexing (A : AlgebraDiagram.Indexing V J) where
  obj (x : VertexString V) : J
  map {x y} (f : ActiveMap true x y) : obj x ⟶ obj y
  active {x y} (f : ActiveMap true x y) : Active (map f)
  map_id (x) : map (.id x) = 𝟙 _
  map_comp {x y z} (f : ActiveMap true x y) (g : ActiveMap true y z) :
    map (f.comp g) = map f ≫ map g

  fst {x l r} (p : CutAt x l r) : obj x ⟶ A.obj l
  snd {x l r} (p : CutAt x l r) : obj x ⟶ obj r
  cuts {x l r} (p : CutAt x l r) : Cuts (fst p) (snd p)
  nat {x y l r l' r'} {p : CutAt x l r} {q : CutAt y l' r'}
      {f : ActiveMap true x y} {g : ActiveMap false l l'} {h : ActiveMap true r r'}
      (e : p.Fits q f g h) :
    map f ≫ fst q = fst p ≫ A.map g ∧
    map f ≫ snd q = snd p ≫ map h
  coassoc {x ab a b c bc} (p : CutAt x ab c) (q : CutAt ab a b)
      (r : CutAt x a bc) (s : CutAt bc b c) :
    fst p ≫ A.fst q = fst r ∧
    fst p ≫ A.snd q = snd r ≫ fst s ∧
    snd r ≫ snd s = snd p
  start (x) : snd (.start x) = 𝟙 _

/-! ## Realization -/

private theorem splitDiagram_map_congr (F : SplitDiagram J C)
    {x y : J} {f g : x ⟶ y} {a : Active f} {b : Active g}
    (h : f = g) : F.map a = F.map b := by subst h; rfl

private theorem splitDiagram_split_empty_right (F : SplitDiagram J C)
    {x e : J} {p : x ⟶ x} {q : x ⟶ e}
    (c : Cuts p q) (eq : p = 𝟙 x) (he : IsEmpty (Slot e)) :
    F.split c ≫ F.obj x ◁ (F.unit he).hom = (ρ_ _).inv := by
  rw [F.flip c.flip, assoc, ← BraidedCategory.braiding_naturality_left,
    F.cons_assoc c.flip eq he, leftUnitor_inv_braiding]

def AlgebraDiagram.Indexing.realize (A : AlgebraDiagram.Indexing V J) (F : SplitDiagram J C) :
    AlgebraDiagram V C where
  obj x := F.obj (A.obj x)
  map f := F.map (A.active f)
  split p := F.split (A.cuts p)
  unit v := (F.unit (A.blank v)).hom
  law := {
    map_id x := (splitDiagram_map_congr F (A.map_id x)).trans (F.map_id _)
    map_comp f g := (splitDiagram_map_congr F (A.map_comp f g)).trans (F.map_comp _ _)
    nat e := F.natural _ _ _ _ _ (A.nat e).1 (A.nat e).2
    coassoc p q r s :=
      F.coassoc (A.cuts q) (A.cuts s) (A.cuts p) (A.cuts r)
        (A.coassoc p q r s).1 (A.coassoc p q r s).2.1 (A.coassoc p q r s).2.2
    start x := F.cons _ (A.start x) _
    finish x := splitDiagram_split_empty_right F _ (A.finish x) _
    normal _ := inferInstance
  }

variable {A : AlgebraDiagram.Indexing V J}

def ModuleDiagram.Indexing.realize (X : ModuleDiagram.Indexing A) (F : SplitDiagram J C) :
    ModuleDiagram (A.realize F) where
  obj x := F.obj (X.obj x)
  map f := F.map (X.active f)
  split p := F.split (X.cuts p)
  law := {
    map_id x := (splitDiagram_map_congr F (X.map_id x)).trans (F.map_id _)
    map_comp f g := (splitDiagram_map_congr F (X.map_comp f g)).trans (F.map_comp _ _)
    nat e := F.natural _ _ _ _ _ (X.nat e).1 (X.nat e).2
    coassoc p q r s :=
      F.coassoc (A.cuts q) (X.cuts s) (X.cuts p) (X.cuts r)
        (X.coassoc p q r s).1 (X.coassoc p q r s).2.1 (X.coassoc p q r s).2.2
    start x := F.cons _ (X.start x) _
  }

theorem AlgebraDiagram.Indexing.segal [Relative C] (A : AlgebraDiagram.Indexing V J)
    {F : SplitDiagram J C} (h : F.Segal) : (A.realize F).Segal :=
  fun _ _ _ p => h (A.cuts p)

theorem ModuleDiagram.Indexing.segal [Relative C] (X : ModuleDiagram.Indexing A)
    {F : SplitDiagram J C} (h : F.Segal) : (X.realize F).Segal :=
  fun _ _ _ p => h (X.cuts p)

def AlgebraDiagram.Indexing.morphism (A : AlgebraDiagram.Indexing V J)
    {F G : SplitDiagram J C} (h : F ⟶ G) : (A.realize F).Hom (A.realize G) where
  app x := h.app (A.obj x)
  maps := {
    nat i := h.natural (A.active i)
    split p := h.split (A.cuts p)
    unit v := h.unit (A.blank v)
  }

def ModuleDiagram.Indexing.morphism (X : ModuleDiagram.Indexing A)
    {F G : SplitDiagram J C} (h : F ⟶ G) :
    ModuleDiagram.Map (A.morphism h) (X.realize F) (X.realize G) where
  app x := h.app (X.obj x)
  maps := {
    nat i := h.natural (X.active i)
    split p := h.split (X.cuts p)
  }

variable {F : J ⥤ K}

def AlgebraDiagram.Indexing.into (A : AlgebraDiagram.Indexing V J) (h : PreservesCuts F) :
    AlgebraDiagram.Indexing V K where
  obj x := F.obj (A.obj x)
  map f := F.map (A.map f)
  active f := h.active (A.active f)
  map_id x := by rw [A.map_id, F.map_id]
  map_comp f g := by rw [A.map_comp, F.map_comp]
  blank v := h.blank _ (A.blank v)
  fst p := F.map (A.fst p)
  snd p := F.map (A.snd p)
  cuts p := h.cuts (A.cuts p)
  nat e := by
    simp only [← F.map_comp]
    exact ⟨congrArg F.map (A.nat e).1, congrArg F.map (A.nat e).2⟩
  coassoc p q r s := by
    simp only [← F.map_comp]
    obtain ⟨e, g, h⟩ := A.coassoc p q r s
    exact ⟨congrArg F.map e, congrArg F.map g, congrArg F.map h⟩
  start x := by rw [A.start, F.map_id]
  finish x := by rw [A.finish, F.map_id]

def ModuleDiagram.Indexing.into (X : ModuleDiagram.Indexing A) (h : PreservesCuts F) :
    ModuleDiagram.Indexing (A.into h) where
  obj x := F.obj (X.obj x)
  map f := F.map (X.map f)
  active f := h.active (X.active f)
  map_id x := by rw [X.map_id, F.map_id]
  map_comp f g := by rw [X.map_comp, F.map_comp]
  fst p := F.map (X.fst p)
  snd p := F.map (X.snd p)
  cuts p := h.cuts (X.cuts p)
  nat e := by
    dsimp only [AlgebraDiagram.Indexing.into]
    simp only [← F.map_comp]
    exact ⟨congrArg F.map (X.nat e).1, congrArg F.map (X.nat e).2⟩
  coassoc p q r s := by
    dsimp only [AlgebraDiagram.Indexing.into]
    simp only [← F.map_comp]
    obtain ⟨e, g, h⟩ := X.coassoc p q r s
    exact ⟨congrArg F.map e, congrArg F.map g, congrArg F.map h⟩
  start x := by rw [X.start, F.map_id]

def AlgebraDiagram.Indexing.reg (A : AlgebraDiagram.Indexing V J) (v : V) :
    ModuleDiagram.Indexing A where
  obj x := A.obj (x.snoc v)
  map f := A.map (f.snoc v)
  active f := A.active _
  map_id x := by rw [ActiveMap.id_snoc, A.map_id]
  map_comp f g := by rw [ActiveMap.comp_snoc, A.map_comp]
  fst p := A.fst (p.snoc v)
  snd p := A.snd (p.snoc v)
  cuts p := A.cuts (p.snoc v)
  nat e := A.nat (e.snoc v)
  coassoc p q r s := A.coassoc (p.snoc v) q (r.snoc v) (s.snoc v)
  start x := A.start (x.snoc v)

structure AlgebraDiagram.Indexing.Map (j : V → W)
    (A : AlgebraDiagram.Indexing V J) (B : AlgebraDiagram.Indexing W J) where
  app (x) : A.obj x ⟶ B.obj (x.relabel j)
  active (x) : Active (app x)
  nat {x y} (i : ActiveMap false x y) :
    A.map i ≫ app y = app x ≫ B.map (i.relabel j)
  fst {x l r} (p : CutAt x l r) :
    app x ≫ B.fst (p.relabel j) = A.fst p ≫ app l
  snd {x l r} (p : CutAt x l r) :
    app x ≫ B.snd (p.relabel j) = A.snd p ≫ app r

variable {j : V → W} {B : AlgebraDiagram.Indexing W J}

structure ModuleDiagram.Indexing.Map (a : AlgebraDiagram.Indexing.Map j A B)
    (X : ModuleDiagram.Indexing A) (Y : ModuleDiagram.Indexing B) where
  app (x) : X.obj x ⟶ Y.obj (x.relabel j)
  active (x) : Active (app x)
  nat {x y} (i : ActiveMap true x y) :
    X.map i ≫ app y = app x ≫ Y.map (i.relabel j)
  fst {x l r} (p : CutAt x l r) :
    app x ≫ Y.fst (p.relabel j) = X.fst p ≫ a.app l
  snd {x l r} (p : CutAt x l r) :
    app x ≫ Y.snd (p.relabel j) = X.snd p ≫ app r

def AlgebraDiagram.Indexing.refl (A : AlgebraDiagram.Indexing V J) :
    AlgebraDiagram.Indexing.Map id A A where
  app _ := 𝟙 _
  active _ := .id _
  nat _ := (comp_id _).trans (id_comp _).symm
  fst _ := (id_comp _).trans (comp_id _).symm
  snd _ := (id_comp _).trans (comp_id _).symm

abbrev ModuleDiagram.Indexing.Hom (X Y : ModuleDiagram.Indexing A) :=
  ModuleDiagram.Indexing.Map A.refl X Y

def AlgebraDiagram.Indexing.Map.realize (a : AlgebraDiagram.Indexing.Map j A B)
    (P : SplitDiagram J C) :
    AlgebraDiagram.Map j (A.realize P) (B.realize P) where
  app x := P.map (a.active x)
  maps := {
    nat i := (P.map_comp _ _).symm.trans <|
      (splitDiagram_map_congr P (a.nat i)).trans (P.map_comp _ _)
    split p := P.natural (A.cuts p) (B.cuts (p.relabel j))
      (a.active _) (a.active _) (a.active _) (a.fst p) (a.snd p)
    unit v := P.unit_natural (a.active (one v)) _ _
  }

variable {a : AlgebraDiagram.Indexing.Map j A B} {X : ModuleDiagram.Indexing A}
  {Y : ModuleDiagram.Indexing B}

def ModuleDiagram.Indexing.Map.realize (f : ModuleDiagram.Indexing.Map a X Y)
    (P : SplitDiagram J C) :
    ModuleDiagram.Map (a.realize P) (X.realize P) (Y.realize P) where
  app x := P.map (f.active x)
  maps := {
    nat i := (P.map_comp _ _).symm.trans <|
      (splitDiagram_map_congr P (f.nat i)).trans (P.map_comp _ _)
    split p := P.natural (X.cuts p) (Y.cuts (p.relabel j))
      (f.active _) (a.active _) (f.active _) (f.fst p) (f.snd p)
  }

def ModuleDiagram.Indexing.Hom.induce {X' : ModuleDiagram.Indexing A} (f : X.Hom X')
    (P : SplitDiagram J C) :
    (X.realize P).Hom (X'.realize P) :=
  (f.realize P).adapt fun x => P.map_id (A.obj x)

def AlgebraDiagram.Indexing.Map.into (a : AlgebraDiagram.Indexing.Map j A B) (h : PreservesCuts F) :
    AlgebraDiagram.Indexing.Map j (A.into h) (B.into h) where
  app x := F.map (a.app x)
  active _ := h.active (a.active _)
  nat i := by simpa only [F.map_comp] using! congrArg F.map (a.nat i)
  fst p := by simpa only [F.map_comp] using! congrArg F.map (a.fst p)
  snd p := by simpa only [F.map_comp] using! congrArg F.map (a.snd p)

def ModuleDiagram.Indexing.Map.into (f : ModuleDiagram.Indexing.Map a X Y) (h : PreservesCuts F) :
    ModuleDiagram.Indexing.Map (a.into h) (X.into h) (Y.into h) where
  app x := F.map (f.app x)
  active _ := h.active (f.active _)
  nat i := by simpa only [F.map_comp] using! congrArg F.map (f.nat i)
  fst p := by simpa only [F.map_comp] using! congrArg F.map (f.fst p)
  snd p := by simpa only [F.map_comp] using! congrArg F.map (f.snd p)

structure AlgebraDiagram.Indexing.Unpair (A L R : AlgebraDiagram.Indexing V J) where
  west (x) : A.obj x ⟶ L.obj x
  east (x) : A.obj x ⟶ R.obj x
  cuts (x) : Cuts (west x) (east x)
  nat {x y} (i : ActiveMap false x y) :
    A.map i ≫ west y = west x ≫ L.map i ∧
    A.map i ≫ east y = east x ≫ R.map i
  grid {x l r} (p : CutAt x l r) :
    west x ≫ L.fst p = A.fst p ≫ west l ∧
    west x ≫ L.snd p = A.snd p ≫ west r ∧
    east x ≫ R.fst p = A.fst p ≫ east l ∧
    east x ≫ R.snd p = A.snd p ≫ east r

variable {L R : AlgebraDiagram.Indexing V J}

structure ModuleDiagram.Indexing.Unpair (s : AlgebraDiagram.Indexing.Unpair A L R)
    (X : ModuleDiagram.Indexing A) (Y : ModuleDiagram.Indexing L)
      (Z : ModuleDiagram.Indexing R) where
  west (x) : X.obj x ⟶ Y.obj x
  east (x) : X.obj x ⟶ Z.obj x
  cuts (x) : Cuts (west x) (east x)
  nat {x y} (i : ActiveMap true x y) :
    X.map i ≫ west y = west x ≫ Y.map i ∧
    X.map i ≫ east y = east x ≫ Z.map i

  grid {x l r} (p : CutAt x l r) :
    west x ≫ Y.fst p = X.fst p ≫ s.west l ∧
    west x ≫ Y.snd p = X.snd p ≫ west r ∧
    east x ≫ Z.fst p = X.fst p ≫ s.east l ∧
    east x ≫ Z.snd p = X.snd p ≫ east r

end

end OAI.CategoryTheory.DG
