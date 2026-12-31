module

public import OAI.NumberTheory.Langlands.DG.Underlying
public import OAI.NumberTheory.Langlands.DG.Boundary

@[expose] public section

noncomputable section

namespace OAI.NumberTheory.Langlands.DG


namespace DGCat.Obj

variable {C : DGCat.{0}} {D : DGCat} (F : Enh C D) {X Y Z : C.Obj}

theorem first_comp {a : C.hom X Y} {b : C.hom Y Z}
    {n} (hb : Deg n b) (db : (C.hom _ _).d b = 0) (da : (C.hom _ _).d a = 0) :
    Homotopic (F.first (C.comp b a)) (D.comp (F.first b) (F.first a)) := by
  refine ⟨-(sign n • F.second b a),?_⟩
  rw [map_neg,map_smul,F.second_relation hb,db,da,second_zero_left,second_zero,
    smul_zero,sub_zero,zero_sub,smul_neg,neg_neg,smul_smul,sign_sq,one_smul]

theorem first_id (X : C.Obj) : Homotopic (F.first (C.id X)) (D.id _) :=
  (D.π_eq_homotopic (x := F.first.cycles 0 (C.zid X)) (y := D.zid _)).mp (F.arr_id X)

end DGCat.Obj
end OAI.NumberTheory.Langlands.DG
