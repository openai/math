module

public import OAI.NumberTheory.Langlands.DG.Anchor.AnchorCells

/-! Extension operations at vertices. -/

@[expose] public section
noncomputable section
namespace OAI.NumberTheory.Langlands.DG

open Shape

variable {I J K L N : Shape}
    {A B C D X Y Z W : DGCat.{0}}

/-- Vertices in split shapes. -/
theorem Shape.splines_vertex {σ : Spl I J K} {i j k}
    (h : σ.obj k = (i,j)) :
    Splines diagOne σ (one.atVertex i) (one.atVertex j) (one.atVertex k) :=
  one.hom_ext h

namespace Anchor

variable {a : Anchor X I A} {b : Anchor Y J B} {c : Anchor Z K C} {d : Anchor W N D}
    {i : I.Obj} {j : J.Obj} {k : K.Obj}

@[instance_reducible]
def pin (a : Anchor X I A) (i : I.Obj) : Strict X A :=
  (vert A i).comp a.hom

theorem res_pin : (one A).res a (Shape.one.atVertex i) = a.pin i :=
  res_point ..

theorem pin_one : (one A).pin Shape.one.v = Strict.id _ := (one A).left

theorem pin_std : (std I A).pin i = vert A i := Strict.comp_id _

theorem Binary.pin_obj {σ : Spl I J K} {m n} (g : Binary a b c σ m n)
    (h : σ.obj k = (i,j)) (x y) :
    (c.pin k).obj (n.obj x y) = m.obj ((a.pin i).obj x) ((b.pin j).obj y) := by
  rw [← res_pin, ← res_pin, ← res_pin]
  exact (binary_one _).res_obj g (splines_vertex h) ..

theorem Binary.pin_wire {σ : Spl I J K} {m n} (g : Binary a b c σ m n)
    (h : σ.obj k = (i,j)) (x y) :
    (c.pin k).wire (n.twin x y) = m.twin ((a.pin i).wire x) ((b.pin j).wire y) := by
  rw [← res_pin, ← res_pin, ← res_pin]
  exact (binary_one _).res_wire g (splines_vertex h) ..

theorem LiftTwo.pin_at {σ : Spl I J K} {m n} (g : LiftTwo a b c σ m n)
    (h : σ.obj k = (i,j)) (x y) :
    (c.pin k).wire (n.point x y) = m.point ((a.pin i).obj x) ((b.pin j).obj y) := by
  rw [← res_pin, ← res_pin, ← res_pin]
  exact (liftTwo_one _).res g (splines_vertex h) ..

theorem LiftThree.pin_at {σ : Spl I J L} {τ : Spl L K N} {l : L.Obj} {v : N.Obj}
    {m n} (g : LiftThree a b c d σ τ m n)
    (h : σ.obj l = (i,j)) (e : τ.obj v = (l,k)) (x y z) :
    (d.pin v).wire (n.point x y z) =
    m.point ((a.pin i).obj x) ((b.pin j).obj y) ((c.pin k).obj z) := by
  rw [← res_pin, ← res_pin, ← res_pin, ← res_pin]
  exact (liftThree_one _).res g (splines_vertex h) (splines_vertex e) ..

end Anchor
end OAI.NumberTheory.Langlands.DG
