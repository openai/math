module

public import OAI.NumberTheory.Langlands.AG.GD.Composition
public import OAI.NumberTheory.Langlands.AG.Limits

/-! Strict pullback of groupoids. -/

@[expose] public section

open CategoryTheory

namespace OAI.NumberTheory.Langlands.AG.GD

variable {k : Type} [CommRing k]
variable {X Y Z : Space k} {G : GD X} {H : GD Y} {K : GD Z}
variable {f : X ⟶ Z} {g : Y ⟶ Z} (F : Map G K f) (J : Map H K g)

open Space

lemma Map.comm_inv_app {A} (x : G.arr A) :
    F.arr.app (G.inv.app x) = K.inv.app (F.arr.app x) := by
  apply K.cancel_right (c := F.arr.app x) (h := by simp) (i := by simp)
  rw [inv_comp, ← F.comp _ _ (by simp), inv_comp, F.map_id, F.tgt]

def strictPB : GD (pb f g) where
  arr := pb F.arr J.arr
  src := {
    app x := ⟨(G.src.app x.val.1, H.src.app x.val.2), by
      rw [← F.src, ← J.src, x.property]⟩
    naturality _ _ := Subtype.ext (Prod.ext (G.src.naturality ..) (H.src.naturality ..))
  }
  tgt := {
    app x := ⟨(G.tgt.app x.val.1, H.tgt.app x.val.2), by
      rw [← F.tgt, ← J.tgt, x.property]⟩
    naturality _ _ := Subtype.ext (Prod.ext (G.tgt.naturality ..) (H.tgt.naturality ..))
  }
  id := {
    app x := ⟨(G.id.app x.val.1, H.id.app x.val.2), by
      rw [F.map_id, J.map_id, x.property]⟩
    naturality _ _ := Subtype.ext (Prod.ext (G.id.naturality ..) (H.id.naturality ..))
  }
  inv := {
    app x := ⟨(G.inv.app x.val.1, H.inv.app x.val.2), by
      rw [F.comm_inv_app, J.comm_inv_app, x.property]⟩
    naturality _ _ := Subtype.ext (Prod.ext (G.inv.naturality ..) (H.inv.naturality ..))
  }
  comp x y h := ⟨(G.comp x.val.1 y.val.1 (congrArg (fun w ↦ w.val.1) h),
    H.comp x.val.2 y.val.2 (congrArg (fun w ↦ w.val.2) h)), by
      rw [F.comp, J.comp]
      exact K.comp_congr x.property y.property⟩
  map_comp _ _ _ _ := Subtype.ext (Prod.ext (G.map_comp ..) (H.map_comp ..))
  src_id _ := Subtype.ext (Prod.ext (G.src_id ..) (H.src_id ..))
  tgt_id _ := Subtype.ext (Prod.ext (G.tgt_id ..) (H.tgt_id ..))
  src_inv _ := Subtype.ext (Prod.ext (G.src_inv ..) (H.src_inv ..))
  tgt_inv _ := Subtype.ext (Prod.ext (G.tgt_inv ..) (H.tgt_inv ..))
  src_comp _ _ _ := Subtype.ext (Prod.ext (G.src_comp ..) (H.src_comp ..))
  tgt_comp _ _ _ := Subtype.ext (Prod.ext (G.tgt_comp ..) (H.tgt_comp ..))
  id_comp _ _ _ := Subtype.ext (Prod.ext (G.id_comp ..) (H.id_comp ..))
  comp_id _ _ _ := Subtype.ext (Prod.ext (G.comp_id ..) (H.comp_id ..))
  comp_inv _ _ := Subtype.ext (Prod.ext (G.comp_inv ..) (H.comp_inv ..))
  inv_comp _ _ := Subtype.ext (Prod.ext (G.inv_comp ..) (H.inv_comp ..))
  assoc _ _ _ _ _ := Subtype.ext (Prod.ext (G.assoc ..) (H.assoc ..))

def strictFst : Map (strictPB F J) G (pb.fst f g) where
  arr := pb.fst F.arr J.arr
  src _ := rfl
  tgt _ := rfl
  comp _ _ _ := rfl

def strictSnd : Map (strictPB F J) H (pb.snd f g) where
  arr := pb.snd F.arr J.arr
  src _ := rfl
  tgt _ := rfl
  comp _ _ _ := rfl

end OAI.NumberTheory.Langlands.AG.GD
