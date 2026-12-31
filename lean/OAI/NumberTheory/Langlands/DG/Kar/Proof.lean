module

public import OAI.NumberTheory.Langlands.DG.Kar.Shrink
public import OAI.NumberTheory.Langlands.DG.Left.FF
public import OAI.NumberTheory.Langlands.DG.Arity.Idempotent
public import OAI.NumberTheory.Langlands.TriCat.Thick

@[expose] public section

noncomputable section

namespace OAI.NumberTheory.Langlands.DG

namespace Kar

open _root_.CategoryTheory Limits


open _root_.OAI.NumberTheory.Langlands.DG.Left

lemma coproducts (D : DGCat) [Stable D] [HasCoproducts.{0} D.Obj] :
    IsIdempotentComplete D.Obj := by
  have : HasCoproducts.{0} D.triCat := inferInstanceAs (HasCoproducts.{0} D.Obj)
  exact ⟨fun _ => Arity.split (C := D.triCat)⟩

theorem exists_completion' (C : DGCat.{0}) [Stable C] :
    ∃ D, ∃ i : Strict C D, Completion i := by
  have := coproducts (C.op.bar ⤇ vec)
  exact exists_of_embed C.J C.J_qff

variable {C D : DGCat.{0}} {i : Strict C D}

theorem modules (h : Completion i) : (i.bar.pull vec).QEquiv := by
  have p : RepPull i.bar := rep_pull_ff i.enh h.qff.enh
  apply Strict.equiv_of_coreflect (coreflect_pull _) (fun z => p.iso z)
  intro Y hy
  apply Diag.isZero_of_ob
  intro j
  obtain ⟨X,⟨r⟩⟩ := h.dense j
  exact vec.triCat.thick_zero.retract (r.map Y.h)
    ((vert vec (K := C.bar) X).exact.isZero hy)


theorem descend (h : Completion i) {A E : DGCat} [IsIdempotentComplete A.Obj]
    (J : Strict A E) (j : J.QFF) (q : (i.bar.pull E).QEquiv) :
    (i.bar.pull A).QEquiv := by
  have := j.full
  have := j.faithful
  refine q.descend (j.post D.bar) (j.post C.bar) (J.post_pull _) ?_
  rintro Y ⟨X,⟨e⟩⟩
  apply Diag.lift_image j
  intro d
  obtain ⟨x,⟨r⟩⟩ := h.dense d
  exact ess J.h (r.map Y.h) ⟨X.ob x,⟨(vert E (K := C.bar) x).h.mapIso e⟩⟩

theorem universal' (h : Completion i) (A : DGCat.{0})
    [IsIdempotentComplete A.Obj] : (i.bar.pull A).QEquiv :=
  descend h A.J A.J_qff (modules_pull (modules h) A.op.bar)


end Kar
end OAI.NumberTheory.Langlands.DG
