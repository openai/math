module

public import OAI.NumberTheory.Langlands.AG.ChowModel
public import OAI.NumberTheory.Langlands.AG.GD.Action.Span.Ferry
public import OAI.NumberTheory.Langlands.AG.SupOp
import OAI.NumberTheory.Langlands.AG.GD.Action.Span.SpanPick

/-!
# Span restriction of focused classes
-/

@[expose] public section
noncomputable section
namespace OAI.NumberTheory.Langlands.AG

open Set _root_.CategoryTheory AG Space

open locus

variable {k : Type} [Field k] [ChowBM k] [Biv (Space k)]
variable {X Y Z W : Space k}
variable [BMLaws (Space k)] [CycleAPI k]

namespace SupOp

variable {s : Set X.Pt} {t : Set Y.Pt}

lemma lax_post (hs : IsClosed s) (ht : IsClosed t)
    {i : Z ⟶ X} (hi : BProper i) {b : Z ⟶ locus s} (e : b ≫ incl s = i)
    {f : Y ⟶ X} (h : ptMap f ⁻¹' s ⊆ t)
    {a : W ⟶ Z} {j : W ⟶ Y} (sq : IsPullback a j i f)
    {d : W ⟶ locus t} (e' : d ≫ incl t = j) (x : Op i) :
    enlarge h (pull f rfl (x.post b e)) = (x.base sq).post d e' := by
  have p := (pb f s).flip
  let g := p.lift (a ≫ b) j (by rw [Category.assoc, e, sq.w])
  have gi : g ≫ incl _ = j := p.lift_snd ..
  have st : IsPullback a g b (preMap f s) := by
    apply IsPullback.of_bot _ _ p
    · rw [gi, e]
      exact sq
    · exact (p.lift_fst ..).symm
  have cs := Carries.of_closed hs
  have ct := Carries.of_closed ht
  have hb : BProper b := .of_comp (e.symm ▸ hi) cs.rep
  have hg : BProper g := hb.base st
  have hup := (Carries.of_closed (hs.preimage (continuous_ptMap f))).proper
  have hsub : BProper (sub h) := .of_comp (by rw [sub_incl]; exact hup) ct.rep
  rw [pull_eq _ _ p, x.post_base hb cs.rep p st gi sq]
  have dg : d = g ≫ sub h := by
    rw [← cancel_mono (incl t), Category.assoc, sub_incl, e', gi]
  subst d
  exact (x.base sq).post_post hg hsub ct.rep gi (sub_incl h) e'

end SupOp

open palette

variable {p : Z ⟶ X} {q : W ⟶ Y}
variable [Orientation k] [FlatBasic k]

omit [BMLaws (Space k)] [CycleAPI k] in
lemma Op.HasDegree.focus {x : Op p} {n : ℤ} (h : x.HasDegree n) (w : Wrap p) :
    (w.focus x).HasDegree n :=
  (h.pick _ w.classifier.diagonal).post w.embark_incl

namespace GD.Action.Span

variable {G : GD X} {H : GD Y} {f : Y ⟶ X}
  {P : G.Action p} {Q : H.Action q} {m : GD.Map H G f} {s : Span P Q m}

lemma Ferries.focus [ChowModelAPI k] (hp : BRep p) (hq : BRep q)
    (pc : IsClosed (cap p Unit)) (qc : IsClosed (cap q Unit))
    (v : s.Valid) (fl : BFlat s.rel 0)
    {u} (h : s.Ferries (α := Unit) some u)
    (a : Wrap p) (b : Wrap q) (x : Op p) :
    SupOp.enlarge h.sub (SupOp.pull u rfl (a.focus x)) = b.focus (s.op x) := by
  have pb := h.pb s v a b
  have hi := v.closedImm.bproper
  have pk := s.pick a.comm b.comm hp hq hi fl
    a.classifier.diagonal b.classifier.diagonal h.over pb x
  have ct := Carries.of_closed qc
  have be : BProper b.embark := .of_comp b.classifier.closedImm.bproper ct.rep
  have ee : (s.hi ≫ b.embark) ≫ incl _ = s.hi ≫ b.mark := rfl
  rw [a.focus_apply, b.focus_apply, pk, SupOp.lax_post pc qc
    a.classifier.closedImm.bproper _ _ pb ee, Op.post_post _ hi be ct.rep _ _ ee]

end GD.Action.Span

end OAI.NumberTheory.Langlands.AG
