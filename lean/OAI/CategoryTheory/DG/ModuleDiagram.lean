import OAI.CategoryTheory.DG.SplitDiagram
import OAI.CategoryTheory.DG.StringSplitting

/-!
Algebra and module diagrams assign objects to composable strings and split them at common vertices.
-/

/-! `AlgebraDiagram V C` with the Segal property presents a weak algebra in the monoidal
category C, with colours V. -/

namespace OAI.CategoryTheory.DG

noncomputable section

set_option backward.isDefEq.respectTransparency false

open VertexString
open _root_.CategoryTheory hiding Arrow
open Category MonoidalCategory

universe v u

variable {V W U : Type} {C : Type u} [Category.{v} C] [MonoidalCategory C]

structure AlgebraDiagram.Law
    (obj : VertexString V → C)
    (map : ∀ {x y}, ActiveMap false x y → (obj x ⟶ obj y))
    (peel : ∀ {x l r}, CutAt x l r → (obj x ⟶ obj l ⊗ obj r))
    (unit : ∀ v, obj (one v) ⟶ 𝟙_ C) : Prop where
  map_id (x) : map (.id x) = 𝟙 _

  map_comp {x y z} (f : ActiveMap false x y) (g : ActiveMap false y z) :
    map (f.comp g) = map f ≫ map g
  nat {x y l r l' r'} {p : CutAt x l r} {q : CutAt y l' r'}
      {f : ActiveMap false x y} {g : ActiveMap false l l'} {h : ActiveMap false r r'}
      (e : p.Fits q f g h) :
    map f ≫ peel q = peel p ≫ (map g ⊗ₘ map h)
  coassoc {x ab a b c bc} (p : CutAt x ab c) (q : CutAt ab a b)
      (r : CutAt x a bc) (s : CutAt bc b c) :
    peel p ≫ peel q ▷ obj c ≫ (α_ _ _ _).hom = peel r ≫ obj a ◁ peel s
  start (x) : peel (.start x) ≫ unit _ ▷ obj x = (λ_ _).inv
  finish (x) : peel (.finish x) ≫ obj x ◁ unit _ = (ρ_ _).inv
  normal (v) : IsIso (unit v)

attribute [reassoc] AlgebraDiagram.Law.map_comp AlgebraDiagram.Law.nat AlgebraDiagram.Law.coassoc
  AlgebraDiagram.Law.start AlgebraDiagram.Law.finish

structure AlgebraDiagram (V : Type) (C : Type u) [Category.{v} C] [MonoidalCategory C] where
  obj : VertexString V → C
  map {x y} (f : ActiveMap false x y) : obj x ⟶ obj y
  split {x l r} (p : CutAt x l r) : obj x ⟶ obj l ⊗ obj r
  unit (v) : obj (one v) ⟶ 𝟙_ C
  law : AlgebraDiagram.Law obj map split unit

instance (A : AlgebraDiagram V C) (v) : IsIso (A.unit v) := A.law.normal v

/-- Coherence laws for modules. -/
structure ModuleDiagram.Law (A : AlgebraDiagram V C) {loose : Bool}
    (obj : VertexString V → C)
    (map : ∀ {x y}, ActiveMap loose x y → (obj x ⟶ obj y))
    (peel : ∀ {x l r}, CutAt x l r → (obj x ⟶ A.obj l ⊗ obj r)) : Prop where
  map_id (x) : map (.id x) = 𝟙 _
  map_comp {x y z} (f : ActiveMap loose x y) (g : ActiveMap loose y z) :
    map (f.comp g) = map f ≫ map g
  nat {x y l r l' r'} {p : CutAt x l r} {q : CutAt y l' r'}
      {f : ActiveMap loose x y} {g : ActiveMap false l l'} {h : ActiveMap loose r r'}
      (e : p.Fits q f g h) :
    map f ≫ peel q = peel p ≫ (A.map g ⊗ₘ map h)
  coassoc {x ab a b c bc} (p : CutAt x ab c) (q : CutAt ab a b)
      (r : CutAt x a bc) (s : CutAt bc b c) :
    peel p ≫ A.split q ▷ obj c ≫ (α_ _ _ _).hom = peel r ≫ A.obj a ◁ peel s
  start (x) : peel (.start x) ≫ A.unit _ ▷ obj x = (λ_ _).inv

attribute [reassoc] ModuleDiagram.Law.map_comp ModuleDiagram.Law.nat ModuleDiagram.Law.coassoc
  ModuleDiagram.Law.start

/-- Left module. -/
structure ModuleDiagram (A : AlgebraDiagram V C) (loose : Bool := true) where
  obj : VertexString V → C
  map {x y} (f : ActiveMap loose x y) : obj x ⟶ obj y
  split {x l r} (p : CutAt x l r) : obj x ⟶ A.obj l ⊗ obj r

  law : ModuleDiagram.Law A obj map split

def AlgebraDiagram.Segal [Relative C] (A : AlgebraDiagram V C) : Prop :=
  ∀ ⦃x l r⦄ (p : CutAt x l r), WeakEq (A.split p)

def ModuleDiagram.Segal [Relative C] {A : AlgebraDiagram V C} {loose} (X : ModuleDiagram A loose) :
    Prop :=
  ∀ ⦃x l r⦄ (p : CutAt x l r), WeakEq (X.split p)

abbrev ModuleDiagram.atVertex {A : AlgebraDiagram V C} {loose} (X : ModuleDiagram A loose)
    (v : V) :=
  X.obj (one v)

/-! ## Maps -/

namespace AlgebraDiagram

structure Maps (j : V → W) (A : AlgebraDiagram V C) (B : AlgebraDiagram W C)
    (app : ∀ x, A.obj x ⟶ B.obj (x.relabel j)) : Prop where
  nat {x y} (f : ActiveMap false x y) :
    A.map f ≫ app y = app x ≫ B.map (f.relabel j)
  split {x l r} (p : CutAt x l r) :
    app x ≫ B.split (p.relabel j) = A.split p ≫ (app l ⊗ₘ app r)
  unit (v) : app (one v) ≫ B.unit (j v) = A.unit v

attribute [reassoc] Maps.nat Maps.split Maps.unit

@[ext] structure Map (j : V → W) (A : AlgebraDiagram V C) (B : AlgebraDiagram W C) where
  app (x) : A.obj x ⟶ B.obj (x.relabel j)
  maps : Maps j A B app

abbrev Hom (A B : AlgebraDiagram V C) := Map id A B

def refl (A : AlgebraDiagram V C) : A.Hom A where
  app _ := 𝟙 _

  maps := {
    nat f := (comp_id _).trans (id_comp _).symm
    split p := by
      change 𝟙 _ ≫ A.split p = A.split p ≫ (𝟙 _ ⊗ₘ 𝟙 _)
      simp
    unit _ := id_comp _
  }

variable {j : V → W} {k : W → U} {A : AlgebraDiagram V C} {B : AlgebraDiagram W C}
  {D : AlgebraDiagram U C}

def Map.comp (f : Map j A B) (g : Map k B D) : Map (k ∘ j) A D where
  app x := f.app x ≫ g.app (x.relabel j)
  maps := {
    nat {x y} i := by
      calc
        _ = f.app x ≫ B.map (i.relabel j) ≫ g.app (y.relabel j) :=
          f.maps.nat_assoc _ _
        _ = (f.app x ≫ g.app (x.relabel j)) ≫
            D.map ((i.relabel j).relabel k) := by rw [g.maps.nat, assoc]
    split {x l r} p := by
      change (f.app x ≫ _) ≫ D.split ((p.relabel j).relabel k) = _
      rw [assoc, g.maps.split (p.relabel j), f.maps.split_assoc p,
        tensorHom_comp_tensorHom]
    unit v := by
      change (f.app (one v) ≫ g.app (one (j v))) ≫ D.unit (k (j v)) = _
      rw [assoc, g.maps.unit, f.maps.unit]
  }

end AlgebraDiagram

namespace ModuleDiagram

variable {loose : Bool} {j : V → W} {k : W → U}
  {A : AlgebraDiagram V C} {B : AlgebraDiagram W C} {D : AlgebraDiagram U C}

structure Maps (a : AlgebraDiagram.Map j A B) (X : ModuleDiagram A loose)
    (Y : ModuleDiagram B loose)
    (app : ∀ x, X.obj x ⟶ Y.obj (x.relabel j)) : Prop where
  nat {x y} (f : ActiveMap loose x y) :
    X.map f ≫ app y = app x ≫ Y.map (f.relabel j)
  split {x l r} (p : CutAt x l r) :
    app x ≫ Y.split (p.relabel j) = X.split p ≫ (a.app l ⊗ₘ app r)

attribute [reassoc] Maps.nat Maps.split

@[ext] structure Map (a : AlgebraDiagram.Map j A B) (X : ModuleDiagram A loose)
    (Y : ModuleDiagram B loose) where
  app (x) : X.obj x ⟶ Y.obj (x.relabel j)
  maps : Maps a X Y app

abbrev Hom (X Y : ModuleDiagram A loose) := Map A.refl X Y

def refl (X : ModuleDiagram A loose) : X.Hom X where
  app _ := 𝟙 _
  maps := {
    nat _ := (comp_id _).trans (id_comp _).symm
    split p := by
      change 𝟙 _ ≫ X.split p = X.split p ≫ (𝟙 _ ⊗ₘ 𝟙 _)
      simp
  }

variable {a a' : AlgebraDiagram.Map j A B} {b : AlgebraDiagram.Map k B D}
  {X : ModuleDiagram A loose} {Y : ModuleDiagram B loose} {Z : ModuleDiagram D loose}

def Map.comp (f : Map a X Y) (g : Map b Y Z) : Map (a.comp b) X Z where
  app x := f.app x ≫ g.app (x.relabel j)
  maps := {
    nat i := by
      rw [f.maps.nat_assoc, g.maps.nat, assoc]
      rfl
    split {x l r} p := by
      rw [assoc, g.maps.split (p.relabel j), f.maps.split_assoc p,
        tensorHom_comp_tensorHom]
      rfl
  }

def Map.adapt (f : Map a X Y) (h : ∀ x, a.app x = a'.app x) :
    Map a' X Y where
  app := f.app
  maps := ⟨f.maps.nat, fun p => by rw [f.maps.split p, h]⟩

def Hom.then {Y Z : ModuleDiagram A loose} (f : ModuleDiagram.Hom X Y) (g : ModuleDiagram.Hom Y Z) :
    ModuleDiagram.Hom X Z :=
  (f.comp g).adapt fun _ => id_comp _

def Map.Weak [Relative C] (f : Map a X Y) : Prop :=
  ∀ x, WeakEq (f.app x)

/-- Map on a bare module slot. -/
abbrev Map.atVertex (f : Map a X Y) (v : V) : X.atVertex v ⟶ Y.atVertex (j v) :=
  f.app (one v)

end ModuleDiagram

/-! ## Reindexing -/

variable {loose : Bool}

def AlgebraDiagram.via (A : AlgebraDiagram W C) (j : V → W) : AlgebraDiagram V C where
  obj x := A.obj (x.relabel j)
  map f := A.map (f.relabel j)
  split p := A.split (p.relabel j)
  unit v := A.unit (j v)
  law := {
    map_id _ := A.law.map_id _
    map_comp f g := A.law.map_comp (f.relabel j) (g.relabel j)
    nat e := A.law.nat (e.relabel j)
    coassoc p q r s := A.law.coassoc (p.relabel j) (q.relabel j) (r.relabel j) (s.relabel j)
    start x := A.law.start (x.relabel j)
    finish x := A.law.finish (x.relabel j)
    normal _ := A.law.normal _
  }

def ModuleDiagram.via {A : AlgebraDiagram W C} (X : ModuleDiagram A loose) (j : V → W) :
    ModuleDiagram (A.via j) loose where
  obj x := X.obj (x.relabel j)
  map f := X.map (f.relabel j)
  split p := X.split (p.relabel j)
  law := {
    map_id _ := X.law.map_id _
    map_comp f g := X.law.map_comp (f.relabel j) (g.relabel j)
    nat e := X.law.nat (e.relabel j)
    coassoc p q r s := X.law.coassoc (p.relabel j) (q.relabel j) (r.relabel j) (s.relabel j)
    start x := X.law.start (x.relabel j)
  }

/-- Discard the contractions onto the module slot. -/
def ModuleDiagram.pre {A : AlgebraDiagram V C} (X : ModuleDiagram A) : ModuleDiagram A false where
  obj := X.obj
  map f := X.map f.flex
  split := X.split
  law := {
    map_id := X.law.map_id
    map_comp f g := X.law.map_comp f.flex g.flex
    nat e := X.law.nat e.flex
    coassoc := X.law.coassoc
    start := X.law.start
  }

def ModuleDiagram.Map.pre {A : AlgebraDiagram V C} {B : AlgebraDiagram W C} {j : V → W}
    {a : AlgebraDiagram.Map j A B} {X : ModuleDiagram A} {Y : ModuleDiagram B} (f : Map a X Y) :
    Map a X.pre Y.pre :=
  ⟨f.app, fun i => f.maps.nat i.flex, f.maps.split⟩

universe v' u'
variable {D : Type u'} [Category.{v'} D] [MonoidalCategory D]
variable {j : V → W} {A : AlgebraDiagram V C} {B : AlgebraDiagram W C}
variable {X : ModuleDiagram A loose} {Y : ModuleDiagram B loose} {a : A.Map j B}

open Functor.OplaxMonoidal

section
variable (F : C ⥤ D) [F.OplaxMonoidal]

private theorem post_nat
    {x l r y l' r' : C}
    {f : x ⟶ y} {g : l ⟶ l'} {h : r ⟶ r'}
    {p : x ⟶ l ⊗ r} {q : y ⟶ l' ⊗ r'}
    (e : f ≫ q = p ≫ (g ⊗ₘ h)) :
    F.map f ≫ F.map q ≫ δ F _ _ =
      (F.map p ≫ δ F _ _) ≫ (F.map g ⊗ₘ F.map h) := by
  rw [← F.map_comp_assoc, e, F.map_comp_assoc, assoc, δ_natural]

private theorem post_start {x e : C}
    {p : x ⟶ e ⊗ x} {i : e ⟶ 𝟙_ C}
    (h : p ≫ i ▷ x = (λ_ _).inv) :
    (F.map p ≫ δ F _ _) ≫ (F.map i ≫ η F) ▷ F.obj x = (λ_ _).inv := by
  rw [comp_whiskerRight, assoc, δ_natural_left_assoc,
    ← F.map_comp_assoc, h, oplax_left_unitality F]

private theorem post_coassoc
    {x ab a b c bc : C} {p : x ⟶ ab ⊗ c} {q : ab ⟶ a ⊗ b}
    {r : x ⟶ a ⊗ bc} {s : bc ⟶ b ⊗ c}
    (e : p ≫ q ▷ c ≫ (α_ _ _ _).hom = r ≫ a ◁ s) :
    (F.map p ≫ δ F _ _) ≫ (F.map q ≫ δ F _ _) ▷ F.obj c ≫ (α_ _ _ _).hom =
      (F.map r ≫ δ F _ _) ≫ F.obj a ◁ (F.map s ≫ δ F _ _) := by
  rw [assoc, comp_whiskerRight, assoc,
    δ_natural_left_assoc, associativity,
    ← F.map_comp_assoc (q ▷ c), ← F.map_comp_assoc, e, F.map_comp_assoc,
    assoc, whiskerLeft_comp, δ_natural_right_assoc]

variable [IsIso (η F)]

def AlgebraDiagram.post (A : AlgebraDiagram V C) : AlgebraDiagram V D where
  obj x := F.obj (A.obj x)
  map f := F.map (A.map f)
  split p := F.map (A.split p) ≫ δ F _ _
  unit v := F.map (A.unit v) ≫ η F
  law := {
    map_id _ := by rw [A.law.map_id, F.map_id]
    map_comp _ _ := by rw [A.law.map_comp, F.map_comp]
    nat e := post_nat F (A.law.nat e)
    coassoc p q r s := post_coassoc F (A.law.coassoc p q r s)
    start x := post_start F (A.law.start x)
    finish x := by
      rw [assoc, whiskerLeft_comp, δ_natural_right_assoc, ← F.map_comp_assoc,
        A.law.finish, oplax_right_unitality F]
    normal v := by infer_instance
  }

def AlgebraDiagram.Map.post (a : Map j A B) : Map j (A.post F) (B.post F) where
  app x := F.map (a.app x)
  maps := {
    nat i := by
      simpa only [F.map_comp] using! congrArg F.map (a.maps.nat i)
    split p := post_nat F (a.maps.split p)
    unit v := by
      change F.map _ ≫ F.map _ ≫ η F = F.map _ ≫ η F
      rw [← F.map_comp_assoc, a.maps.unit]
  }

/-- Apply an oplax monoidal functor to module data. -/
def ModuleDiagram.post (X : ModuleDiagram A loose) : ModuleDiagram (A.post F) loose where
  obj x := F.obj (X.obj x)
  map f := F.map (X.map f)
  split p := F.map (X.split p) ≫ δ F _ _
  law := {
    map_id _ := by rw [X.law.map_id, F.map_id]
    map_comp _ _ := by rw [X.law.map_comp, F.map_comp]
    nat e := post_nat F (X.law.nat e)
    coassoc p q r s := post_coassoc F (X.law.coassoc p q r s)
    start x := post_start F (X.law.start x)
  }

def ModuleDiagram.Map.post (f : Map a X Y) : Map (a.post F) (X.post F) (Y.post F) where
  app x := F.map (f.app x)
  maps := {
    nat i := by
      simpa only [F.map_comp] using! congrArg F.map (f.maps.nat i)
    split p := post_nat F (f.maps.split p)
  }

end

/-! ## Products and tensoring -/

section
variable {A' : AlgebraDiagram V D} {B' : AlgebraDiagram W D}
variable {X' : ModuleDiagram A' loose} {Y' : ModuleDiagram B' loose} {a' : A'.Map j B'}

def AlgebraDiagram.pair (A : AlgebraDiagram V C) (A' : AlgebraDiagram V D) :
    AlgebraDiagram V (C × D) where
  obj x := (A.obj x, A'.obj x)
  map f := ⟨A.map f, A'.map f⟩
  split p := ⟨A.split p, A'.split p⟩
  unit v := ⟨A.unit v, A'.unit v⟩
  law := {
    map_id x := Prod.hom_ext (A.law.map_id x) (A'.law.map_id x)
    map_comp f g := Prod.hom_ext (A.law.map_comp f g) (A'.law.map_comp f g)
    nat e := Prod.hom_ext (A.law.nat e) (A'.law.nat e)
    coassoc p q r s := Prod.hom_ext (A.law.coassoc p q r s) (A'.law.coassoc p q r s)
    start x := Prod.hom_ext (A.law.start x) (A'.law.start x)
    finish x := Prod.hom_ext (A.law.finish x) (A'.law.finish x)
    normal v := (isIso_prod_iff _ _).mpr ⟨A.law.normal v, A'.law.normal v⟩
  }

def AlgebraDiagram.Map.pair (a : Map j A B) (a' : Map j A' B') :
    Map j (A.pair A') (B.pair B') where
  app x := ⟨a.app x, a'.app x⟩

  maps := {
    nat i := Prod.hom_ext (a.maps.nat i) (a'.maps.nat i)
    split p := Prod.hom_ext (a.maps.split p) (a'.maps.split p)
    unit v := Prod.hom_ext (a.maps.unit v) (a'.maps.unit v)
  }

def ModuleDiagram.pair (X : ModuleDiagram A loose) (X' : ModuleDiagram A' loose) :
    ModuleDiagram (A.pair A') loose where
  obj x := (X.obj x, X'.obj x)
  map f := ⟨X.map f, X'.map f⟩
  split p := ⟨X.split p, X'.split p⟩
  law := {
    map_id x := Prod.hom_ext (X.law.map_id x) (X'.law.map_id x)
    map_comp f g := Prod.hom_ext (X.law.map_comp f g) (X'.law.map_comp f g)
    nat e := Prod.hom_ext (X.law.nat e) (X'.law.nat e)
    coassoc p q r s := Prod.hom_ext (X.law.coassoc p q r s) (X'.law.coassoc p q r s)
    start x := Prod.hom_ext (X.law.start x) (X'.law.start x)
  }

def ModuleDiagram.Map.pair (f : Map a X Y) (f' : Map a' X' Y') :
    Map (a.pair a') (X.pair X') (Y.pair Y') where
  app x := ⟨f.app x, f'.app x⟩
  maps := {
    nat i := Prod.hom_ext (f.maps.nat i) (f'.maps.nat i)
    split p := Prod.hom_ext (f.maps.split p) (f'.maps.split p)
  }

end

variable [BraidedCategory C]
variable {A' : AlgebraDiagram V C} {B' : AlgebraDiagram W C}
variable {X' : ModuleDiagram A' loose} {Y' : ModuleDiagram B' loose} {a' : A'.Map j B'}

def AlgebraDiagram.tensor (A A' : AlgebraDiagram V C) : AlgebraDiagram V C where
  obj x := A.obj x ⊗ A'.obj x
  map f := A.map f ⊗ₘ A'.map f
  split p := (A.split p ⊗ₘ A'.split p) ≫ tensorδ _ _ _ _
  unit v := (A.unit v ⊗ₘ A'.unit v) ≫ η (MonoidalCategory.tensor C)
  law := ((A.pair A').post (MonoidalCategory.tensor C)).law

def AlgebraDiagram.Map.tensor (a : Map j A B) (a' : Map j A' B') :
    Map j (A.tensor A') (B.tensor B') where
  app x := a.app x ⊗ₘ a'.app x
  maps := ((a.pair a').post (MonoidalCategory.tensor C)).maps

def ModuleDiagram.tensor (X : ModuleDiagram A loose) (X' : ModuleDiagram A' loose) :
    ModuleDiagram (A.tensor A') loose where
  obj x := X.obj x ⊗ X'.obj x
  map f := X.map f ⊗ₘ X'.map f
  split p := (X.split p ⊗ₘ X'.split p) ≫ tensorδ _ _ _ _
  law := ((X.pair X').post (MonoidalCategory.tensor C)).law

def ModuleDiagram.Map.tensor (f : Map a X Y) (f' : Map a' X' Y') :
    Map (a.tensor a') (X.tensor X') (Y.tensor Y') where
  app x := f.app x ⊗ₘ f'.app x
  maps := ((f.pair f').post (MonoidalCategory.tensor C)).maps

end

end OAI.CategoryTheory.DG
