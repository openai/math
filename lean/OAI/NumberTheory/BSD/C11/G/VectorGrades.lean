module
public import OAI.NumberTheory.BSD.C05.Energy.Grad.MatrixFlag
public import OAI.NumberTheory.BSD.C11.Mural.Degree

/-! # Grading matrix degrees on a mural -/

public section
noncomputable section

namespace OAI.NumberTheory.BSD
open Paints HeckeWeil.AR ShaFiniteness
variable {P : Paint}

section
variable {L M : Type*} [RankLat L] [RankLat M] {f : L → M}

private lemma unique {D : Degree L} {E F : Degree M}
    (h : D.FullEmbedding E f) (g : D.FullEmbedding F f) : E = F := by
  apply Degree.ext
  · intro y
    constructor
    · intro hy
      obtain ⟨x,rfl⟩ := h.surj hy
      exact (g.reg _).mpr ((h.reg _).mp hy)
    · intro hy
      obtain ⟨x,rfl⟩ := g.surj hy
      exact (h.reg _).mpr ((g.reg _).mp hy)
  · intro y hy
    obtain ⟨x,rfl⟩ := h.surj hy
    rw [h.d,g.d]

lemma Paints.MatrixDegree.exists_fullEmbedding (D : MatrixDegree P L)
    (h : Embed 1 f) : ∃ E, D.FullEmbedding E f := by
  let d (y : M) := D.d (Function.invFun f y)
  let r (y : M) := ∃ x, D.reg x ∧ f x = y
  have df (x) : d (f x) = D.d x :=
    congrArg D.d (Function.leftInverse_invFun (h.injective one_pos) x)
  let E := MatrixDegree.of r d
    ⟨_,D.reg_bot,h.bot⟩ ⟨_,D.reg_top,h.top⟩
    (by rintro _ _ ⟨_,ha,rfl⟩ ⟨_,hb,rfl⟩; exact ⟨_,D.reg_inf ha hb,h.inf ..⟩)
    (by rintro _ _ ⟨_,ha,rfl⟩ ⟨_,hb,rfl⟩; exact ⟨_,D.reg_sup ha hb,h.sup ..⟩)
    (by rw [← h.bot, df, D.d_bot])
    (by
      rintro _ _ ⟨_,ha,rfl⟩ ⟨_,hb,rfl⟩
      rw [← h.inf, ← h.sup, df, df, df, df]
      exact D.supermod ha hb)
    (by
      obtain ⟨k,hk⟩ := D.bdd
      refine ⟨k, ?_⟩
      rintro _ ⟨x,hx,rfl⟩
      exact (df x).trans_le (hk x hx))
  refine ⟨E, .mk' h (fun x hx => ?_) (fun _ hy => hy)⟩
  have rx : r (f x) := ⟨_,hx,rfl⟩
  exact ⟨rx,(MatrixDegree.d_of rx).trans (df x)⟩

lemma Paints.MatrixDegree.fullEmbedding_of_view
    {D : MatrixDegree P L} {E : MatrixDegree P M}
    (h : ∀ A, 0 ≤ A → (D.view A).FullEmbedding (E.view A) f) :
    D.FullEmbedding E f where
  embed := (h 0 le_rfl).embed
  reg := (h 0 le_rfl).reg
  surj := (h 0 le_rfl).surj
  d x := P.eq_of_probe fun i v => by
    have hp := P.probe_nonneg i v
    rw [← D.d_view hp, ← E.d_view hp]
    exact (h _ hp).d x

/-- Explicit-proof version of view_graded for kernel efficiency. -/
lemma Paints.MatrixDegree.view_graded' (D : MatrixDegree P L) {g : Grading L}
    {A} (r : D.GradingRegular g) (s : (D.view A).GradingRegular g) (ha : 0 ≤ A) :
    (D.graded r).view A = (D.view A).graded s := D.view_graded ha r

end

namespace C11.G
variable {I : Type} [PartialOrder I] [Fintype I] {C : Stage} [C.Full]
variable {W V : C.Obj} {m : Mural I W V}
variable {D : MatrixDegree P W.Cut} {E : MatrixDegree P V.Cut}

lemma exists_grades
    (h : ∀ A, 0 ≤ A → m.net.Flat (D.view A)) :
    ∃ E : MatrixDegree P V.Cut, ∀ A, 0 ≤ A → (D.view A).Grades (E.view A) m 0 := by
  have r : D.GradingRegular m.net.grading := (D.gradingRegular_view 0).mp (h 0 le_rfl).gradingRegular
  obtain ⟨E,he⟩ := (D.graded r).exists_fullEmbedding m.linearEmb_embed
  refine ⟨E,fun A ha => ?_⟩
  have g := (D.view A).grades_grade m (h A ha) 0
  have v := he.view A
  rw [D.view_graded' r g.flat.gradingRegular ha] at v
  rw [unique v g.fullEmbedding_linearEmb_zero]
  exact g

lemma graded_embed
    (h : ∀ A, 0 ≤ A → (D.view A).Grades (E.view A) m 0) :
    ∃ r : D.GradingRegular m.net.grading, (D.graded r).FullEmbedding E m.linearEmb := by
  refine ⟨(D.gradingRegular_view 0).mp (h 0 le_rfl).flat.gradingRegular,
    MatrixDegree.fullEmbedding_of_view (fun A ha => ?_)⟩
  rw [D.view_graded' _ (h A ha).flat.gradingRegular ha]
  exact (h A ha).fullEmbedding_linearEmb_zero

end C11.G
end OAI.NumberTheory.BSD
