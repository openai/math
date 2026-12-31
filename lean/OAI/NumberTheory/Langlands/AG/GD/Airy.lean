module

public import OAI.NumberTheory.Langlands.AG.GD.Action
public import OAI.NumberTheory.Langlands.AG.ChartedDefs

/-! # Airy groupoids: lifting open maps -/

@[expose] public section

noncomputable section

open CategoryTheory

namespace OAI.NumberTheory.Langlands.AG
open Space

variable {k : Type} [Field k] {X Y Z : Space k} {G : GD X}

namespace GD

/-- Source maps give open maps with charted domain, universally for
base changes to charted spaces. -/
structure Airy (G : GD X) : Prop where
  base {P Y : Space k} {a : P ⟶ G.arr} {b : P ⟶ Y} {f : Y ⟶ X} :
    IsPullback a b G.src f → Charted Y → Charted P ∧ IsOpenMap (ptMap b)

lemma Airy.arr (h : G.Airy) (hx : Charted X) :
    Charted G.arr ∧ IsOpenMap (ptMap G.src) :=
  h.base (.id_horiz _) hx

lemma Airy.action (h : G.Airy) {f : Y ⟶ X} (A : G.Action f) : A.gd.Airy where
  base t := h.base (t.paste_horiz (pb.isPullback _ _))

lemma Airy.pb (h : G.Airy) (f : Y ⟶ X) (hy : Charted Y) :
    Charted (pb G.src f) ∧ IsOpenMap (ptMap (pb.snd G.src f)) :=
  h.base (pb.isPullback ..) hy

end GD
end OAI.NumberTheory.Langlands.AG
