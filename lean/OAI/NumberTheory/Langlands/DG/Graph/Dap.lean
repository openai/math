module

public import OAI.NumberTheory.Langlands.DG.Glimmer

/-! # Partial map on a quiver -/

@[expose] public section

noncomputable section


namespace OAI.NumberTheory.Langlands.DG.Graph

open CategoryTheory Limits Filter

/-- Partially defined map of graphs. `has` can depend on edge;
for the edge-map it is used in conjunction with vertex guards. -/
structure Dap (G H : Graph) where
  ok : G.Obj → Prop
  has : ∀ {v w}, G.edge v w → Prop
  obj : ∀ v, ok v → H.Obj
  map : ∀ {v w} (e : G.edge v w), has e →
    ∀ a b, H.edge (obj v a) (obj w b)

namespace Dap

variable {G H K : Graph} {C : Type*} [Category* C]

def ofMap (f : G.Map H) : G.Dap H where
  ok _ := True
  has _ := True
  obj v _ := f.obj v
  map e _ _ _ := f.map e

def pre (f : H.Dap K) (g : G.Map H) : G.Dap K where
  ok v := f.ok (g.obj v)
  has e := f.has (g.map e)
  obj v := f.obj (g.obj v)
  map e := f.map (g.map e)

def post (f : G.Dap H) (g : H.Map K) : G.Dap K where
  ok := f.ok
  has := @f.has
  obj v h := g.obj (f.obj v h)
  map e a b c := g.map (f.map e a b c)

/-- Isomorphisms comparing a representation with the partial pullback. -/
structure Gloss (f : G.Dap H) (x : G.Rep C) (y : H.Rep C) where
  iso : ∀ v h, x.obj v ≅ y.obj (f.obj v h)
  nat : ∀ {v w} (e : G.edge v w) h a b,
    x.map e ≫ (iso w b).hom = (iso v a).hom ≫ y.map (f.map e h a b)

section Fill

variable [HasZeroObject C] (f : G.Dap H) (x : H.Rep C)

open Classical
open scoped ZeroObject

def fillObj (v : G.Obj) : C :=
  if h : f.ok v then x.obj (f.obj v h) else 0

def leg (v) (h) : f.fillObj x v ≅ x.obj (f.obj v h) :=
  eqToIso (dite_eq_left h)

variable [HasZeroMorphisms C]

def fill : G.Rep C where
  obj := f.fillObj x
  map {v w} e := if a : f.ok v ∧ f.ok w ∧ f.has e then
    (f.leg x v a.1).hom ≫ x.map (f.map e a.2.2 a.1 a.2.1) ≫ (f.leg x w a.2.1).inv
    else 0

def gloss : Gloss f (f.fill x) x where
  iso := f.leg x
  nat {v w} e h a b := by
    dsimp only [fill]
    rw [dite_eq_left (And.intro a ⟨b,h⟩), Category.assoc, Category.assoc,
      Iso.inv_hom_id, Category.comp_id]

def iso (v) (a) : (f.fill x).obj v ≅ x.obj (f.obj v a) :=
  (f.gloss x).iso v a

theorem nat {v w} (e : G.edge v w) (h) (a) (b) :
    (f.fill x).map e ≫ (f.iso x w b).hom =
      (f.iso x v a).hom ≫ x.map (f.map e h a b) :=
  (f.gloss x).nat e h a b

end Fill

namespace Gloss

variable {f : G.Dap H} {x x' : G.Rep C} {y y' : H.Rep C}

def pre (g : Gloss f x y) (k : K.Map G) :
    Gloss (f.pre k) (x.pre k) y where
  iso v := g.iso (k.obj v)
  nat e := g.nat (k.map e)

def post {D : Type*} [Category* D] (g : Gloss f x y) (F : C ⥤ D) :
    Gloss f (x.post F) (y.post F) where
  iso v h := F.mapIso (g.iso v h)
  nat {v w} e h a b := by
    have q := congrArg F.map (g.nat e h a b)
    rw [Functor.map_comp, Functor.map_comp] at q
    exact q

end Gloss

variable {I : Type*} {l : Filter I} {T : I → Graph}

structure Total (l : Filter I) (d : ∀ i, G.Dap (T i)) : Prop where
  ok (v) : ∀ᶠ i in l, (d i).ok v
  has {v w} (e : G.edge v w) : ∀ᶠ i in l, (d i).has e

namespace Total

variable {d : ∀ i, G.Dap (T i)}

theorem pre (t : Total l d) (k : K.Map G) : Total l (fun i => (d i).pre k) where
  ok v := t.ok (k.obj v)
  has e := t.has (k.map e)

theorem post (t : Total l d) {S : I → Graph} (k : ∀ i, (T i).Map (S i)) :
    Total l (fun i => (d i).post (k i)) where
  ok := t.ok
  has := t.has

variable {X : I → Type*} [∀ i, Category* (X i)] [∀ i, HasZeroMorphisms (X i)]

theorem glimmers (t : Total l d) {x y : ∀ i, G.Rep (X i)}
    (f : ∀ i v, (d i).ok v → ((x i).obj v ≅ (y i).obj v))
    (n : ∀ {v w} (e : G.edge v w), ∀ᶠ i in l, (d i).has e → ∀ a b,
      (x i).map e ≫ (f i w b).hom = (f i v a).hom ≫ (y i).map e) :
    Glimmers l x y := by
  apply Glimmers.of_partial _ t.ok f
  intro v w e
  filter_upwards [t.has e, n e] with i a b
  exact b a

theorem gloss (t : Total l d) {x y : ∀ i, G.Rep (X i)} {z : ∀ i, (T i).Rep (X i)}
    (f : ∀ i, (d i).Gloss (x i) (z i)) (g : ∀ i, (d i).Gloss (y i) (z i)) :
    Glimmers l x y := by
  apply t.glimmers (fun i v a => (f i).iso v a ≪≫ ((g i).iso v a).symm)
  intro v w e
  exact Eventually.of_forall fun i h a b => by
    simp only [Iso.trans_hom, Iso.symm_hom, Category.assoc]
    rw [← Category.assoc, (f i).nat e h a b, Category.assoc]
    congr 1
    rw [Iso.eq_inv_comp, ← Category.assoc, ← (g i).nat e h a b]
    simp

variable [∀ i, HasZeroObject (X i)]

theorem fill_pre (t : Total l d) (k : K.Map G) (z : ∀ i, (T i).Rep (X i)) :
    Glimmers l (fun i => ((d i).fill (z i)).pre k)
      (fun i => ((d i).pre k).fill (z i)) :=
  (t.pre k).gloss (fun i => ((d i).gloss _).pre k) (fun _ => Dap.gloss _ _)

theorem fill_post {Y : I → Type*} [∀ i, Category* (Y i)]
    [∀ i, HasZeroMorphisms (Y i)] [∀ i, HasZeroObject (Y i)]
    (t : Total l d) (z : ∀ i, (T i).Rep (X i)) (F : ∀ i, X i ⥤ Y i) :
    Glimmers l (fun i => ((d i).fill (z i)).post (F i))
      (fun i => (d i).fill ((z i).post (F i))) :=
  t.gloss (fun i => ((d i).gloss _).post (F i)) (fun _ => Dap.gloss _ _)

theorem fill_iso (t : Total l d) {x y : ∀ i, (T i).Rep (X i)}
    (h : ∀ᶠ i in l, Nonempty (x i ≅ y i)) :
    Glimmers l (fun i => (d i).fill (x i)) (fun i => (d i).fill (y i)) := by
  apply Glimmers.of_partial (fun i v => Nonempty (x i ≅ y i) ∧ (d i).ok v)
    (fun v => h.and (t.ok v)) (fun i v a =>
      (d i).iso (x i) v a.2 ≪≫ asIso (a.1.some.hom.app _) ≪≫ ((d i).iso (y i) v a.2).symm)
  intro v w e
  filter_upwards [t.has e] with i he a b
  simp only [Iso.trans_hom, Iso.symm_hom, asIso_hom, Category.assoc]
  rw [← Category.assoc, (d i).nat _ e he a.2 b.2, Category.assoc]
  congr 1
  rw [← Category.assoc, a.1.some.hom.naturality, Category.assoc]
  congr 1
  rw [Iso.eq_inv_comp, ← Category.assoc, ← (d i).nat _ e he a.2 b.2]
  simp

end Total
end Dap
end OAI.NumberTheory.Langlands.DG.Graph
