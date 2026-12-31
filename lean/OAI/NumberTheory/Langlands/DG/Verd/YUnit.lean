module

public import OAI.NumberTheory.Langlands.DG.Verd.YHom
public import OAI.NumberTheory.Langlands.DG.Left.FF
public import OAI.NumberTheory.Langlands.DG.UnderlyingFunctor

@[expose] public section

noncomputable section

namespace OAI.NumberTheory.Langlands.DG

namespace Verd

open _root_.CategoryTheory Limits DGCat Vec _root_.OAI.NumberTheory.Langlands.DG.Left Arity

variable {C D : DGCat.{0}}

variable (q : Enh C D)

theorem existence (X : C.Obj) :
    ∃ p : C.y.h.obj X.op ⟶ (q.pre vec).h.obj (D.y.h.obj (q.h.obj X).op),
      H 0 (atV p X) (C.yId X) = D.yId (q.h.obj X) :=
  (C.y_rep X).desc _

def unit (X : C.Obj) := (existence q X).choose

theorem unit_eval (X) : H 0 (atV (unit q X) X) (C.yId X) = D.yId (q.h.obj X) :=
  (existence q X).choose_spec

theorem universal_eval (X : C.Obj) {Z : Enh D vec} (g : D.y.h.obj (q.h.obj X).op ⟶ Z) :
    H 0 (atV (unit q X ≫ (q.pre vec).h.map g) X) (C.yId X) =
      H 0 (atV g (q.h.obj X)) (D.yId (q.h.obj X)) := by
  rw [atV_comp,H_comp,LinearMap.comp_apply,unit_eval,atV_pre]
  rfl

theorem natural {X Y : C.Obj} (f : X ⟶ Y) :
    C.y.h.map (C.opHom f) ≫ unit q X =
      unit q Y ≫ (q.pre vec).h.map (D.y.h.map (D.opHom (q.h.map f))) := by
  apply (C.y_rep Y).ext
  refine Eq.trans ?_
    ((universal_eval q Y (D.y.h.map (D.opHom (q.h.map f)))).trans (lift_eval _)).symm
  rw [atV_comp,H_comp,LinearMap.comp_apply,lift_eval]
  exact y_comparison_eval q X (unit q X) (unit_eval q X) Y 0 (C.asExt f)

theorem universal (X : C.Obj) (Z : Enh D vec) :
    Function.Bijective (fun g : D.y.h.obj (q.h.obj X).op ⟶ Z =>
      unit q X ≫ (q.pre vec).h.map g) := by
  apply ((C.y_rep X ((q.pre vec).h.obj Z)).of_comp_iff' _).mp
  convert! D.y_rep (q.h.obj X) Z using 1
  exact funext (universal_eval q X)

end Verd
end OAI.NumberTheory.Langlands.DG
