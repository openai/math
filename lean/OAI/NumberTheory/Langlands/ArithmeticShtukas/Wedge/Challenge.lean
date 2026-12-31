module

public import OAI.NumberTheory.Langlands.DG.QuiverRep
public import OAI.NumberTheory.Langlands.DG.Tri

/-!
# Test operation

For grid pricing, we allow pricing any fixed operation on graph representations,
provided it is isomorphism invariant and commutes with exact postcomposition.
The intended examples are cone expressions.
-/

@[expose] public section

noncomputable section

namespace OAI.NumberTheory.Langlands.ArithmeticShtukas.Wedge

open CategoryTheory DG

structure Challenge (G : DG.Graph) where
  val {D : DGCat.{0}} [Stable D] : G.Rep D.Obj → D.Obj

variable {G : DG.Graph}

structure Challenge.OK (q : Challenge G) : Prop where
  iso {D : DGCat.{0}} [Stable D] {x y : G.Rep D.Obj} (i : x ≅ y) :
    Nonempty (q.val x ≅ q.val y)
  post {C D : DGCat.{0}} [Stable C] [Stable D] (F : C.Obj ⥤ D.Obj)
    (ex : TriCat.Exact (C := C.triCat) (D := D.triCat) F) (x : G.Rep C.Obj) :
    Nonempty (q.val (x.post F) ≅ F.obj (q.val x))

end OAI.NumberTheory.Langlands.ArithmeticShtukas.Wedge
