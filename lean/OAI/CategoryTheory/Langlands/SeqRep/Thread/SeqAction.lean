module

public import OAI.NumberTheory.Langlands.PanelRule
public import OAI.CategoryTheory.Langlands.SeqRep

/-!
# Panel operators along sequences
-/

@[expose] public section

noncomputable section

namespace OAI.CategoryTheory.Langlands.SeqRep

open NumberTheory.Langlands

open scoped Ac

variable {J Ω : Type} {c d : J → Ac.{0}} {C D : Ac.{0}}
  {p : SeqRep C c} {q : SeqRep D d}
  {F : AF C D} {f : ∀ i, AF (c i) (d i)}
  {a : ∀ i, Panel.Action Ω (f i)}

namespace Thread

/-- Transfer panel action. -/
def action (h : p.Thread q F f) (a : ∀ i, Panel.Action Ω (f i)) : Panel.Action Ω F :=
  fun g => h.trans h (fun i => a i g)

variable (h : p.Thread q F f)

theorem action_arrow {X x} (hx : p.Obj X x) (g : Panel.Gen Ω) :
    q.Arrow ((h.action a g).app X) (fun i => (a i g).app (x i)) :=
  h.trans_arrow h (fun i => a i g) hx

theorem eval_arrow {X x} (hx : p.Obj X x) (w : Panel.Word Ω) :
    q.Arrow (((h.action a).eval w).app X) (fun i => ((a i).eval w).app (x i)) := by
  induction w with
  | atom g => exact h.action_arrow hx g
  | id => exact (h.obj hx).aid_arrow
  | seq _ _ hu hv => exact hu.seq hv
  | compl _ hu =>
    simp only [Panel.Action.eval, AT.sub_app, AT.id_app]
    exact (h.obj hx).aid_arrow.sub hu

theorem algebraic (ha : ∀ i, (a i).Algebraic) :
    (h.action a).Algebraic :=
  fun x y hr X => (h.eval_arrow (a := a) (p.rep_obj X) x).congr
    (h.eval_arrow (p.rep_obj X) y) fun i => ha i hr _

end Thread

end OAI.CategoryTheory.Langlands.SeqRep
