module

public import OAI.NumberTheory.Langlands.DG.DMapH
public import OAI.NumberTheory.Langlands.DG.Post

/-! # Diagrams on dg arrows -/

@[expose] public section

noncomputable section


namespace OAI.NumberTheory.Langlands.DG

open CategoryTheory

variable {A B C : DGCat.{0}} {K L : Shape}

namespace DMap

def diag (F : A ⟶ B) (K : Shape) : (K ⤇ A) ⟶ (K ⤇ B) :=
  mk (F.rep.post K)

theorem diag_mk (F : Enh A B) (K) : (mk F).diag K = mk (F.post K) :=
  mk_eq.mpr ⟨(postFunctor K A B).h.mapIso (mkRepIso F)⟩

theorem diag_id (A) (K) : diag (𝟙 A) K = 𝟙 _ := by
  rw [← mk_eta,diag_mk,DGCat.Obj.eta_post,mk_eta]

theorem diag_comp (F : A ⟶ B) (G : B ⟶ C) (K) :
    (F ≫ G).diag K = F.diag K ≫ G.diag K := by
  induction F using ind
  induction G using ind
  rw [← mk_comp,diag_mk,DGCat.Obj.comp_post,mk_comp,diag_mk,diag_mk]

theorem diag_arr (F : Strict A B) (K) : F.arr.diag K = (F.post K).arr := by
  unfold Strict.arr; rw [diag_mk,Strict.enh_post]

/-- The endofunctor of diagrams on dg categories. -/
def diagram (K : Shape) : DGCat.{0} ⥤ DGCat.{0} where
  obj A := K ⤇ A
  map F := F.diag K
  map_id _ := diag_id ..
  map_comp _ _ := diag_comp ..

instance (F : A ⟶ B) [IsIso F] (K) : IsIso (F.diag K) := (diagram K).map_isIso F


theorem diag_inv (F : A ⟶ B) [IsIso F] (K) : (inv F).diag K = inv (F.diag K) :=
  (diagram K).map_inv F

@[reassoc] theorem diag_vert (F : A ⟶ B) (v : K.Obj) :
    F.diag K ≫ (vert B v).arr = (vert A v).arr ≫ F := by
  induction F using ind
  rw [diag_mk, Strict.arr, Strict.arr, ← mk_comp, Strict.enh_comp, DGCat.Obj.vert_post, mk_comp]

@[reassoc] theorem diag_pull (F : A ⟶ B) (r : K.Hom L) :
    F.diag L ≫ (r.pull B).arr = (r.pull A).arr ≫ F.diag K := by
  induction F using ind
  rw [diag_mk,diag_mk, Strict.arr, Strict.arr, ← mk_comp,
    Strict.enh_comp, DGCat.Obj.pull_post, mk_comp]

def objDiag (F : A ⟶ B) (X : Diag K A) :
    (F.diag K).obj X ≅ F.rep.comp X := objMk (F.rep.post K) X

end DMap
end OAI.NumberTheory.Langlands.DG
