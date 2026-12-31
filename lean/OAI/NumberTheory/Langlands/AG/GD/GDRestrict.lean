module

public import OAI.NumberTheory.Langlands.AG.GD.Composition

/-!
# Full restriction to new objects
-/

@[expose] public section

namespace OAI.NumberTheory.Langlands.AG.GD
open CategoryTheory hiding Arrow

variable {k : Type} [CommRing k]
  {X Y Z : Space k} {A : CommAlgCat.{0} k}

namespace Restrict

variable (G : GD X) (f : Y ⟶ X)

@[ext] structure Arrow (A : CommAlgCat.{0} k) where
  left : Y A
  right : Y A
  val : G.arr A
  edge : G.Edge val (f.app left) (f.app right)

def arrows : Space k where
  obj := Arrow G f
  map φ a := ⟨Y.map φ a.left,Y.map φ a.right,G.arr.map φ a.val,
    by rw [f.naturality,f.naturality]; exact a.edge.map φ⟩
  map_id a := Arrow.ext (Y.map_id _) (Y.map_id _) (G.arr.map_id _)
  map_comp φ ψ a := Arrow.ext (Y.map_comp ..) (Y.map_comp ..) (G.arr.map_comp ..)

def src : arrows G f ⟶ Y where
  app := Arrow.left
  naturality _ _ := rfl

def tgt : arrows G f ⟶ Y where
  app := Arrow.right
  naturality _ _ := rfl

def val : arrows G f ⟶ G.arr where
  app := Arrow.val
  naturality _ _ := rfl

def unit : Y ⟶ arrows G f where
  app y := ⟨y,y,_,G.edge_id _⟩
  naturality φ y := Arrow.ext rfl rfl ((f ≫ G.id).naturality φ y)

def inv : arrows G f ⟶ arrows G f where
  app a := ⟨_,_,_,a.edge.inv⟩
  naturality φ a := Arrow.ext rfl rfl (G.inv.naturality φ a.val)

def comp (a b : Arrow G f A) (h : a.right = b.left) : Arrow G f A :=
  let k : G.Edge a.val (f.app a.left) (f.app b.left) := by rw [← h]; exact a.edge
  ⟨_,_,_,k.comp b.edge⟩

end Restrict

open Restrict

def restrict (G : GD X) (f : Y ⟶ X) : GD Y where
  arr := arrows G f
  src := Restrict.src G f
  tgt := Restrict.tgt G f
  id := unit G f
  inv := Restrict.inv G f
  comp := Restrict.comp G f
  map_comp _ _ _ _ := Arrow.ext rfl rfl (G.map_comp ..)
  src_id _ := rfl
  tgt_id _ := rfl
  src_inv _ := rfl
  tgt_inv _ := rfl
  src_comp _ _ _ := rfl
  tgt_comp _ _ _ := rfl
  id_comp _ _ h := Arrow.ext h rfl (G.id_comp ..)
  comp_id _ _ h := Arrow.ext rfl h.symm (G.comp_id ..)
  comp_inv a _ := Arrow.ext rfl rfl ((G.comp_inv ..).trans (congrArg _ a.edge.src))
  inv_comp a _ := Arrow.ext rfl rfl ((G.inv_comp ..).trans (congrArg _ a.edge.tgt))
  assoc _ _ _ _ _ := Arrow.ext rfl rfl (G.assoc ..)

def restrictMap (G : GD X) (f : Y ⟶ X) : Map (G.restrict f) G f where
  arr := val G f
  src a := a.edge.src
  tgt a := a.edge.tgt
  comp _ _ _ := rfl

variable {G : GD X} {H : GD Z} {f : Y ⟶ X} {g : Z ⟶ X}

def Map.lift (a : Map H G g) (u : Z ⟶ Y) (h : u ≫ f = g) :
    Map H (G.restrict f) u where
  arr := {
    app b := ⟨u.app (H.src.app b),u.app (H.tgt.app b),a.arr.app b,
      ⟨(a.src b).trans (congrArg (fun t : Z ⟶ X => t.app (H.src.app b)) h.symm),
       (a.tgt b).trans (congrArg (fun t : Z ⟶ X => t.app (H.tgt.app b)) h.symm)⟩⟩
    naturality φ b := Arrow.ext ((H.src ≫ u).naturality φ b)
      ((H.tgt ≫ u).naturality φ b) (a.arr.naturality φ b)
  }
  src _ := rfl
  tgt _ := rfl
  comp _ _ _ := Arrow.ext (congrArg u.app (H.src_comp ..))
    (congrArg u.app (H.tgt_comp ..)) (a.comp ..)

variable {g' : Z ⟶ X}

/-- Natural transformation -/
structure Transform (a : Map H G g) (b : Map H G g') where
  obj : Z ⟶ G.arr
  edge {A : _} (x : Z A) : G.Edge (obj.app x) (g.app x) (g'.app x)
  natural {A : _} (d : H.arr A) :
    G.comp (obj.app (H.src.app d)) (b.arr.app d) (by rw [(edge _).tgt,b.src]) =
    G.comp (a.arr.app d) (obj.app (H.tgt.app d)) (by rw [(edge _).src,a.tgt])

def Transform.ofEq {a : Map H G g} {b : Map H G g'} (eq0 : g = g')
    (eq1 : a.arr = b.arr) : Transform a b where
  obj := g ≫ G.id
  edge x := by subst g'; exact G.edge_id _
  natural d := (G.id_comp ..).trans
    ((congrArg (fun t : H.arr ⟶ G.arr => t.app d) eq1.symm).trans (G.comp_id ..).symm)

def Transform.lift (a : Map H G g) (u : Z ⟶ Y) (h : u ≫ f = g) :
    Transform ((a.lift u h).trans (G.restrictMap f)) a := .ofEq h rfl

end OAI.NumberTheory.Langlands.AG.GD
