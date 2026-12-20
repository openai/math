module

public import OAI.NumberTheory.BSD.C09.Chart.SubquotLink
public import OAI.NumberTheory.BSD.C09.Chart.SubquotSq
public import OAI.NumberTheory.BSD.C09.Chart.SubquotTensor
public import OAI.NumberTheory.BSD.Cat.NaryLink

/-!
# Operations on linked subquotients

Compatibility with inducing maps, intervals, spans and tensors.
-/

@[expose] public section

namespace OAI.NumberTheory.ShaFiniteness.Stage.AddFun.Link

open Obj

variable {C D : Stage} {F : AddFun C D} [F.LExact] [F.RExact]

section
variable {A B X Y : C.Obj} {a b x y : D.Obj}
variable {l : F.Link A a} {m : F.Link X x} {r : F.Link B b} {s : F.Link Y y}
variable {q : A.Subquot X} {q' : a.Subquot x} {p : B.Subquot Y} {p' : b.Subquot y}

@[xfer] theorem relCut.interval_subquot
    {U N : A.Cut} {u n : a.Cut} (hu : l.relCut U u) (hn : l.relCut N n) :
    l.relSubquot (l.interval hu hn) (.interval U N) (.interval u n) :=
  relSubquot_iff.mpr (hu.interval_corr hn)

namespace relSubquot

theorem relHom_of_sq (h : l.relSubquot m q q') (k : r.relSubquot s p p')
    {f : A ⟶ₒ B} {f' : a ⟶ₒ b} (hf : l.relHom r f f')
    {g : X ⟶ₒ Y} {g' : x ⟶ₒ y} (t : q.Sq p f g) (t' : q'.Sq p' f' g') :
    m.relHom s g g' :=
  (h.sq k hf (m.rel_map s g) t).unique t'

theorem relIso_of_sqIso (h : l.relSubquot m q q') (k : r.relSubquot s p p')
    {e : A ≅ₒ B} {e' : a ≅ₒ b} (he : l.relIso r e e')
    {d : X ≅ₒ Y} {d' : x ≅ₒ y} (t : q.SqIso p e d) (t' : q'.SqIso p' e' d') :
    m.relIso s d d' :=
  h.relHom_of_sq k he.hom t.hom t'.hom

@[xfer] theorem intervalIso (h : l.relSubquot m q q') :
    (l.interval (h.pull m.rel_bot) (h.pull m.rel_top)).relIso m
      q.intervalIso q'.intervalIso :=
  ((h.pull m.rel_bot).interval_subquot _).relIso_of_sqIso h l.rel_refl
    q.sqIso_intervalIso q'.sqIso_intervalIso

@[xfer] theorem induced (h : l.relSubquot m q q') (k : r.relSubquot s p p')
    {f : A ⟶ₒ B} {f' : a ⟶ₒ b} (hf : l.relHom r f f') (hb ht) :
    m.relHom s (q.induced p f hb ht) (q'.induced p' f'
      (hf.map_le (h.pull m.rel_bot) (k.pull s.rel_bot) hb)
      (hf.map_le (h.pull m.rel_top) (k.pull s.rel_top) ht)) :=
  h.relHom_of_sq k hf (q.sq_induced ..) (q'.sq_induced ..)

@[xfer] theorem inducedIso (h : l.relSubquot m q q') (k : r.relSubquot s p p')
    {e : A ≅ₒ B} {e' : a ≅ₒ b} (he : l.relIso r e e') (hb ht) :
    m.relIso s (q.inducedIso p e hb ht) (q'.inducedIso p' e'
      ((he.hom.map (h.pull m.rel_bot)).congr_eq (k.pull s.rel_bot) hb)
      ((he.hom.map (h.pull m.rel_top)).congr_eq (k.pull s.rel_top) ht)) :=
  h.relIso_of_sqIso k he (q.sqIso_inducedIso _ _ hb ht) (q'.sqIso_inducedIso _ _ _ _)

section
variable {Z : C.Obj} {z : D.Obj} {n : F.Link Z z}
variable {i : Z ⟶ₒ A} {i' : z ⟶ₒ a} {j : Z ⟶ₒ X} {j' : z ⟶ₒ x}

theorem of_span (hi : n.relHom l i i') (hj : n.relHom m j j')
    (h : q.Span i j) (k : q'.Span i' j') : l.relSubquot m q q' := by
  rw [← h.ofSpan_eq, ← k.ofSpan_eq]
  exact hi.ofSpan hj _ _

theorem map_span (h : l.relSubquot m q q')
    (hi : n.relHom l i i') (hj : n.relHom m j j')
    (t : q.Span i j) : q'.Span i' j' := by
  rw [← t.ofSpan_eq] at h
  rw [h.unique (hi.ofSpan hj _ _)]
  exact Subquot.span_ofSpan ..

theorem span_iff [F.Faithful] (h : l.relSubquot m q q')
    (hi : n.relHom l i i') (hj : n.relHom m j j') :
    q'.Span i' j' ↔ q.Span i j := by
  refine ⟨fun t => ?_, h.map_span hi hj⟩
  have g := hi.ofSpan hj (hi.reflect_injective t.injective) (hj.reflect_surjective t.surjective)
  rw [← (g.eq_iff h).mp t.ofSpan_eq]
  exact Subquot.span_ofSpan ..

end
end relSubquot

section

variable [C.Tensor] [C.TensorFlat] [D.Tensor] [D.TensorFlat] [F.Monoidal]

@[xfer] theorem relSubquot.tens (h : l.relSubquot m q q') (k : r.relSubquot s p p') :
    (l.tens r).relSubquot (m.tens s) (q.tens p) (q'.tens p') :=
  (h.incl.tens k.incl).ofSpan (h.proj.tens k.proj) _ _

theorem subquot_tens (l : F.Link A a) (m : F.Link X x) (r : F.Link B b) (s : F.Link Y y)
    (q : A.Subquot X) (p : B.Subquot Y) :
    (l.tens r).subquot (m.tens s) (q.tens p) =
      (l.subquot m q).tens (r.subquot s p) :=
  (l.rel_subquot m q).tens (r.rel_subquot s p)

end
end

section
variable [C.Tensor] [C.TensorFlat] [D.Tensor] [D.TensorFlat] [F.Monoidal]
variable {ι : Type*} [Finite ι] {A X : ι → C.Obj} {a x : ι → D.Obj}
variable {l : ∀ i, F.Link (A i) (a i)} {m : ∀ i, F.Link (X i) (x i)}

@[xfer] theorem relSubquot.tensor
    {q : ∀ i, (A i).Subquot (X i)} {q' : ∀ i, (a i).Subquot (x i)}
    (h : ∀ i, (l i).relSubquot (m i) (q i) (q' i)) :
    (tensor l).relSubquot (tensor m) (.tensor q) (.tensor q') :=
  (relHom.tensor fun i => (h i).incl).ofSpan (relHom.tensor fun i => (h i).proj) _ _

variable (l m)

theorem subquot_tensor (q : ∀ i, (A i).Subquot (X i)) :
    (tensor l).subquot (tensor m) (.tensor q) =
      .tensor (fun i => (l i).subquot (m i) (q i)) :=
  relSubquot.tensor fun i => (l i).rel_subquot (m i) (q i)

end

end OAI.NumberTheory.ShaFiniteness.Stage.AddFun.Link
