module

public import OAI.NumberTheory.Langlands.DG.Left.Criterion

@[expose] public section

noncomputable section

namespace OAI.NumberTheory.Langlands.DG

namespace Left

open _root_.CategoryTheory Limits Vec Arity

variable {K : Shape}

open DGCat

variable {C D : DGCat.{0}}

theorem y_comparison_eval (F : Enh C D) (i : C.Obj)
    (p : C.y.obj i.op ⟶ (F.pre vec).obj (D.y.obj (F.ob i).op))
    (hp : H 0 (atV p i) (C.yId i) = D.yId (F.ob i))
    (j : C.Obj) (n) (f : C.Ext i j n) :
    H n (atV p j) f = F.extMap f := by
  have e : ((F.pre vec).obj (D.y.obj (F.ob i).op)).extMap f =
      (D.y.obj (F.ob i).op).extMap (F.extMap f) :=
    (D.y.obj (F.ob i).op).comp_extMap F f
  rw [y_eval p (j := j) f,hp,e]
  exact D.y_id_action _

theorem rep_pull_ff (F : Enh C D) (h : F.QFF) : RepPull F.barMap := by
  intro i
  refine ⟨_, _, D.y_rep (F.ob i), ?_⟩
  let Y := (F.pre vec).obj (D.y.obj (F.ob i).op)
  obtain ⟨p,hp⟩ := (C.y_rep i).desc (Z := Y) (D.yId (F.ob i))
  have : IsIso p := by
    apply isIso_of_atV
    intro j
    apply Vec.isIso
    intro n
    have eq : ⇑(H n (atV p j)) = (fun f : C.Ext i j n => F.extMap f) :=
      funext (y_comparison_eval F i p hp j n)
    rw [eq]
    exact h i j n
  change Represents i Y (D.yId (F.ob i))
  rw [← hp]
  exact (C.y_rep i).iso (asIso p)

theorem morita_ff [Stable D] (F : Enh C D) (h : F.QFF) (g : D.Generates F.ob) :
    F.barMap.Morita :=
  criterion (rep_pull_ff F h) (builds_generates _ g)

end Left
end OAI.NumberTheory.Langlands.DG
