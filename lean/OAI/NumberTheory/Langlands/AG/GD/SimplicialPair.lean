module

public import OAI.NumberTheory.Langlands.AG.GD.GDRestrict
public import OAI.NumberTheory.Langlands.AG.GD.Discrete
public import OAI.NumberTheory.Langlands.AG.Limits

/-!
# Čech groupoid
-/

@[expose] public noncomputable section
namespace OAI.NumberTheory.Langlands.AG.GD

open CategoryTheory Space
variable {k : Type} [CommRing k] {X Y Z T : Space k} {G : GD X} {H : GD Y} {I : GD Z}

def pair (f : X ⟶ Y) : GD X where
  arr := pb f f
  src := pb.fst ..
  tgt := pb.snd ..
  id := pb.lift (𝟙 X) (𝟙 X) rfl
  inv := pb.lift (pb.snd ..) (pb.fst ..) (pb.condition f f).symm
  comp a b h := ⟨(a.val.1,b.val.2),a.2.trans ((congrArg f.app h).trans b.2)⟩
  map_comp _ _ _ _ := rfl
  src_id _ := rfl
  tgt_id _ := rfl
  src_inv _ := rfl
  tgt_inv _ := rfl
  src_comp _ _ _ := rfl
  tgt_comp _ _ _ := rfl
  id_comp _ _ h := Subtype.ext (Prod.ext h rfl)
  comp_id _ _ h := Subtype.ext (Prod.ext rfl h.symm)
  comp_inv _ _ := rfl
  inv_comp _ _ := rfl
  assoc _ _ _ _ _ := rfl

set_option backward.isDefEq.respectTransparency.types false in
/-- Change of cover -/
def pairMap {f : X ⟶ Y} {g : Z ⟶ T} {u : X ⟶ Z} {v : Y ⟶ T}
    (h : u ≫ g = f ≫ v) : Map (pair f) (pair g) u where
  arr := pb.lift (pb.fst .. ≫ u) (pb.snd .. ≫ u) (by
    simp only [Category.assoc,h]
    exact congrArg (fun p => p ≫ v) (pb.condition f f))
  src _ := rfl
  tgt _ := rfl
  comp _ _ _ := rfl

def pairToDiscrete (f : X ⟶ Y) : Map (pair f) (discrete Y) f where
  arr := pb.fst .. ≫ f
  src _ := rfl
  tgt a := a.2
  comp _ _ _ := rfl

variable {f f' : X ⟶ Y} {g g' : Y ⟶ Z}

def Transform.pre {a : Map G H f} {b : Map G H f'} (t : Transform a b)
    {u : T ⟶ X} {D : GD T} (c : Map D G u) : Transform (c.trans a) (c.trans b) where
  obj := u ≫ t.obj
  edge x := t.edge (u.app x)
  natural d := by
    simpa only [c.src,c.tgt,Map.trans,Space.comp_app] using t.natural (c.arr.app d)

def Transform.post {a : Map G H f} {b : Map G H f'} (t : Transform a b) (c : Map H I g) :
    Transform (a.trans c) (b.trans c) where
  obj := t.obj ≫ c.arr
  edge x := (t.edge x).push c
  natural d := by
    simpa only [c.comp,Map.trans,Space.comp_app] using congrArg c.arr.app (t.natural d)

/-- Transformations lift uniquely along a full restriction. -/
def Transform.intoRestriction {u v : X ⟶ T} {p : T ⟶ Y}
    {a : Map G (H.restrict p) u} {b : Map G (H.restrict p) v}
    (t : Transform (a.trans (H.restrictMap p)) (b.trans (H.restrictMap p))) :
    Transform a b where
  obj := {
    app x := ⟨u.app x,v.app x,_,t.edge x⟩
    naturality φ x := Restrict.Arrow.ext (u.naturality φ x) (v.naturality φ x)
      (t.obj.naturality φ x)
  }
  edge _ := ⟨rfl,rfl⟩
  natural d := Restrict.Arrow.ext (a.src d).symm (b.tgt d) (t.natural d)

end OAI.NumberTheory.Langlands.AG.GD
