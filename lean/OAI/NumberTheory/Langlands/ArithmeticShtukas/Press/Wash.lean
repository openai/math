module

public import OAI.NumberTheory.Langlands.ArithmeticShtukas.Press.Time
public import OAI.NumberTheory.Langlands.Stock.Fuse

/-!
# Changing coefficients and tags
-/

@[expose] public section

noncomputable section

namespace OAI.NumberTheory.Langlands.ArithmeticShtukas.Press

open Filter
open scoped Ac

open CategoryTheory

variable {K K' : Ac} [Tensor K] [Tensor K'] {S S' : Store}
  (W : Stock K S) (V : Stock K' S')

/-- Wire substitution; no laws required here. -/
structure Recipe where
  obj : K → K'
  map {u v} (f : W.arr u v) : V.arr (obj u) (obj v)

def Recipe.id : Recipe W W := ⟨fun X => X, fun f => f⟩

variable {W V}

@[instance_reducible]
def Recipe.fuse {V : Stock K S'} (σ : W.Fuse V) : Recipe W V where
  obj X := X
  map := σ.map

/-- Color identification via a functor between rooms. -/
structure Bottle (P : Paint W) (P' : Paint V) (w : Recipe W V) where
  post : P.room ⥤ P'.room
  pour (u) : P'.coat (w.obj u) ≅ post.obj (P.coat u)
  pours {u v} (f : W.arr u v) :
    P'.dye (w.map f) ≫ (pour v).hom = (pour u).hom ≫ post.map (P.dye f)

variable {L : Type}

@[instance_reducible]
def Track.change {tick : L → L → Type} {u} (t : Track W tick u) (w : Recipe W V) :
    Track V tick (fun i => w.obj (u i)) where
  step r := w.map (t.step r)

namespace Canvas

variable {D D' : Type} [SmallCategory D] [Preadditive D] [SmallCategory D'] [Preadditive D']
  (C : Canvas W L D) (C' : Canvas V L D')

/-- Substitution on coefficients walking along both layers. -/
structure Wash (w : Recipe W V) (F : D ⥤ D') extends Bottle C.toPaint C'.toPaint w where
  path (i) : C.see i ⋙ post ≅ F ⋙ C'.see i

variable {C C'} {w : Recipe W V} {F : D ⥤ D'} (m : C.Wash C' w F)
  {tick : L → L → Type}

def Wash.leg (i) (X) : m.post.obj ((C.see i).obj X) ≅ (C'.see i).obj (F.obj X) :=
  (m.path i).app X

def Wash.Set (τ : C.Time tick) (τ' : C'.Time tick) : Prop :=
  ∀ (X : D) ⦃i j⦄ (r : tick i j),
    m.post.map ((τ.line r).app X) ≫ (m.leg j X).hom =
      (m.leg i X).hom ≫ (τ'.line r).app (F.obj X)

variable [Preorder L] {X Y : D} {u v : L → K}

namespace Tag

def change (a : C.Tag X u) : C'.Tag (F.obj X) (fun i => w.obj (u i)) where
  ink i := (m.pour (u i)).hom ≫ m.post.map (a.ink i) ≫ (m.leg i X).hom
  high := by filter_upwards [a.high] with i hi; infer_instance

variable {a : C.Tag X u} {b : C.Tag Y v}

theorem Spells.change {f : X ⟶ Y} {s : ∀ i, W.arr (u i) (v i)} (h : a.Spells b f s) :
    (a.change m).Spells (b.change m) (F.map f) (fun i => w.map (s i)) := by
  filter_upwards [h] with i hi
  have path : m.post.map ((C.see i).map f) ≫ (m.leg i Y).hom =
      (m.leg i X).hom ≫ (C'.see i).map (F.map f) :=
    (m.path i).hom.naturality f
  dsimp only [Tag.change]
  rw [← Category.assoc, m.pours, Category.assoc, ← Category.assoc (m.post.map _),
    ← m.post.map_comp, hi, m.post.map_comp, Category.assoc, path]
  simp only [Category.assoc]

variable {m}

theorem Ticks.change {τ : C.Time tick} {τ' : C'.Time tick}
    {t : Track W tick u} (h : a.Ticks τ t) (hm : m.Set τ τ') :
    (a.change m).Ticks τ' (t.change w) := by
  filter_upwards [h] with ij hi r
  dsimp only [Track.change, Tag.change]
  rw [← Category.assoc, m.pours, Category.assoc, ← Category.assoc (m.post.map _),
    ← m.post.map_comp, hi, m.post.map_comp, Category.assoc, hm]
  simp only [Category.assoc]

end Tag
end Canvas

end OAI.NumberTheory.Langlands.ArithmeticShtukas.Press
