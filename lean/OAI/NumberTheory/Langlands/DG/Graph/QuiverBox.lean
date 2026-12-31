module

public import OAI.NumberTheory.Langlands.DG.QuiverRep

/-! # Box (cartesian) product of graphs -/

@[expose] public section

noncomputable section


namespace OAI.NumberTheory.Langlands.DG.Graph

open CategoryTheory

variable (G H : Graph)

inductive BoxEdge : G.Obj × H.Obj → G.Obj × H.Obj → Type
| horizontal {x y} (e : G.edge x y) (a : H.Obj) : BoxEdge (x,a) (y,a)
| vertical (x : G.Obj) {a b} (e : H.edge a b) : BoxEdge (x,a) (x,b)

abbrev box : Graph where
  Obj := G.Obj × H.Obj
  edge := BoxEdge G H

def row (a : H.Obj) : Map G (G.box H) where
  obj x := (x,a)
  map e := .horizontal e a

def col (x : G.Obj) : Map H (G.box H) where
  obj a := (x,a)
  map e := .vertical x e

variable {G H}

def Map.box {G' H' : Graph} (f : Map G G') (g : Map H H') :
    Map (G.box H) (G'.box H') where
  obj p := (f.obj p.1, g.obj p.2)
  map e := match e with
  | .horizontal u a => .horizontal (f.map u) (g.obj a)
  | .vertical x v => .vertical (f.obj x) (g.map v)

lemma Map.box_id : (Map.id G).box (Map.id H) = Map.id (G.box H) := by
  unfold box id
  congr 1
  funext _ _ e
  cases e <;> rfl

lemma Map.box_comp {G' H' G'' H'' : Graph} (f : Map G G') (g : Map H H')
    (f' : Map G' G'') (g' : Map H' H'') :
    (f.box g).comp (f'.box g') = (f.comp f').box (g.comp g') := by
  unfold comp box
  congr 1
  funext _ _ e
  cases e <;> rfl

namespace Rep

variable {C D : Type*} [Category* C] [Category* D]
variable (x : (G.box H).Rep C)

abbrev row (a : H.Obj) : G.Rep C := x.pre (Graph.row G H a)
abbrev col (i : G.Obj) : H.Rep C := x.pre (Graph.col G H i)

def Quiet : Prop :=
  ∀ {i j a b} (e : G.edge i j) (f : H.edge a b),
    x.map (.vertical i f) ≫ x.map (.horizontal e b) =
    x.map (.horizontal e a) ≫ x.map (.vertical j f)

lemma Quiet.pre {x : (G.box H).Rep C} (h : x.Quiet) {G' H' : Graph}
    (f : Map G' G) (g : Map H' H) : (x.pre (f.box g)).Quiet :=
  fun e e' => h (f.map e) (g.map e')

lemma Quiet.post {x : (G.box H).Rep C} (h : x.Quiet)
    (F : C ⥤ D) : (x.post F).Quiet := by
  intro _ _ _ _ e f
  simp only [post_obj, ← F.map_comp, h e f]

def curry (h : x.Quiet) : G.Rep (H.Rep C) where
  obj := x.col
  map e := { app := fun a => x.map (.horizontal e a), naturality := h e }

def uncurry (y : G.Rep (H.Rep C)) : (G.box H).Rep C where
  obj p := (y.obj p.1).obj p.2
  map e := match e with
  | .horizontal e a => (y.map e).app a
  | .vertical i f => (y.obj i).map f

lemma quiet_uncurry (y : G.Rep (H.Rep C)) : y.uncurry.Quiet :=
  fun e f => (y.map e).naturality f

lemma curry_uncurry (y : G.Rep (H.Rep C)) :
    y.uncurry.curry y.quiet_uncurry = y := rfl

lemma uncurry_curry (h : x.Quiet) :
    (x.curry h).uncurry = x := by
  cases x
  unfold uncurry curry
  congr 1
  funext _ _ e
  cases e <;> rfl

def boxIso (y : (G.box H).Rep C)
    (c : ∀ i a, x.obj (i,a) ≅ y.obj (i,a))
    (hh : ∀ {i j} (e : G.edge i j) a,
      x.map (.horizontal e a) ≫ (c j a).hom = (c i a).hom ≫ y.map (.horizontal e a))
    (hv : ∀ i {a b} (f : H.edge a b),
      x.map (.vertical i f) ≫ (c i b).hom = (c i a).hom ≫ y.map (.vertical i f)) :
    x ≅ y :=
  isoMk (fun p => c p.1 p.2) (by
    intro _ _ e; cases e
    · exact hh _ _
    · exact hv _ _)

variable {x}

/-- Iso on the whole box from isos of columns. -/
def colIso {y : (G.box H).Rep C} (hx : x.Quiet) (hy : y.Quiet)
    (c : ∀ i, x.col i ≅ y.col i)
    (h : ∀ {i j} (e : G.edge i j),
      (x.curry hx).map e ≫ (c j).hom = (c i).hom ≫ (y.curry hy).map e) :
    x ≅ y :=
  boxIso x y (fun i a => isoAt (c i) a)
    (fun e a => congrArg (fun u => u.app a) (h e)) (fun i => (c i).hom.naturality)

end Rep

end OAI.NumberTheory.Langlands.DG.Graph
