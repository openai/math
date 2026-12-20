module
public import OAI.NumberTheory.BSD.RADCOM.Pencil.Positive.Pencil
public import OAI.NumberTheory.BSD.RADCOM.Pencil.Push
import OAI.NumberTheory.BSD.RADCOM.Pencil.Product
import OAI.NumberTheory.BSD.RADCOM.Pencil.Constant

/-! Products, constants and pushing forward for pens on positive definite widths. -/

public section

namespace OAI.NumberTheory.BSD.RADCOM.Pen

variable {C D : Sheet} [C.Linear KB] {s t : Finset ℕ}

lemma constant_pd (T : Tower) [T.Laws] [Laws] [C.Reg] (X : C.Ob) :
    (constant T X).PD ∅ :=
  ⟨constant_ex X, constant_linear T X, rfl, pdDom_empty.symm⟩

variable {T : Tower} {F G : Pen T C}

lemma PD.push [D.Linear KB] (L : C.Map D) [L.ExactOn] [L.Linear KB]
    (h : F.PD s) (hf : F.All L.Dom) :
    (F.push L).PD s :=
  ⟨h.ex.push L hf, h.linear.push L hf, h.supp, h.dom⟩

lemma PD.pushT [D.Linear KB] (h : F.PD s) (L : C.Map D) [L.Total] [L.ExactOn] [L.Linear KB] :
    (F.push L).PD s :=
  h.push L fun _ _ => L.dom_all _

variable [C.Tensor]

lemma IsOne.pd (h : F.IsOne) : F.PD ∅ :=
  ⟨h.toEx, h.toLinear, h.supp, h.dom.trans pdDom_empty.symm⟩

lemma PD.ready [C.Biexact] (h : F.PD s) (k : G.PD t) (d : Disjoint s t) :
    F.Ready G :=
  .of_biexact (h.disjoint k d) h.lex k.lex h.linear k.linear

variable [C.Compatible KB]

lemma PD.tensR {X : C.Ob} (h : F.PD s) (hx : X.Flat) : (F.tensR X).PD s :=
  ⟨h.ex.tensR hx, h.linear.tensR X, h.supp, h.dom⟩

lemma PD.tensL {X : C.Ob} (h : F.PD s) (hx : X.Flat) : (F.tensL X).PD s :=
  ⟨h.ex.tensL hx, h.linear.tensL X, h.supp, h.dom⟩

variable [C.Reg] [T.Laws] [Laws]

lemma PD.prod' (h : F.PD s) (k : G.PD t) (r : F.Ready G) :
    (F.prod G).PD (s ∪ t) := by
  have d : Disjoint s t := h.supp ▸ k.supp ▸ r.disjoint
  refine ⟨r.ex h.ex k.ex, r.linear, ?_, h.prod_dom k d⟩
  rw [prod_supp, h.supp, k.supp]

lemma PD.prod [C.Biexact] (h : F.PD s) (k : G.PD t) (d : Disjoint s t) :
    (F.prod G).PD (s ∪ t) :=
  h.prod' k (h.ready k d)

end OAI.NumberTheory.BSD.RADCOM.Pen
