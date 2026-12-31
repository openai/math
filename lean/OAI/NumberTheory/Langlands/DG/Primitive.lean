module

public import OAI.NumberTheory.Langlands.DG.DGVertex

@[expose] public section

noncomputable section

namespace OAI.NumberTheory.Langlands.DG

/-- Reduced coproduct vanishes. -/
structure PreShape.Prim (K : PreShape) {i j} (a : K.edge i j) : Prop where
  eps : K.eps a = 0
  delta : K.delta a = K.join (K.point j) a + K.join a (K.point i)

theorem PreShape.Arrow.prim {K : PreShape} {i j} {a : K.edge i j} (h : K.Arrow a) :
    K.Prim a := ⟨h.eps,h.delta⟩

theorem PreShape.Hom.prim {K L : PreShape} (f : K.Hom L) {i j} {a : K.edge i j} (h : K.Prim a) :
    L.Prim (f.map a) where
  eps := (f.map_eps _).trans h.eps
  delta := by
    rw [f.map_delta,h.delta,map_add,f.duoMap_join,f.duoMap_join,f.map_point,f.map_point]

open Shape

theorem DGCat.Obj.d_on_prim {K : Shape} {D : DGCat} (f : Diag K D)
    {i j n} {a : K.edge i j} (ha : Deg n a) (h : K.Prim a) :
    (D.hom _ _).d (f.on a) = -f.on ((K.edge i j).d a) := by
  apply eq_neg_of_add_eq_zero_left
  have e := f.on_d a
  rw [h.delta,map_add,cross_join,cross_join,
    Gr.signs_apply _ (K.deg_point j),Gr.signs_apply _ ha] at e
  simpa [f.point] using e

end OAI.NumberTheory.Langlands.DG
