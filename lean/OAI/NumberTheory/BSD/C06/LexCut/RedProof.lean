module
public import OAI.NumberTheory.BSD.C06.LexCut.RedWidth
public import OAI.NumberTheory.BSD.C06.Lex.LaxBasic
public import OAI.NumberTheory.BSD.C06.Lex.WidthGrid
import OAI.NumberTheory.BSD.C06.Lex.LaxCriterion
import OAI.NumberTheory.BSD.C06.LexCut.RedPropagate
import OAI.NumberTheory.BSD.Central.Point.Exact
import OAI.NumberTheory.BSD.AG.VB.Subquot

/-!
# Good reduction

The point functor is respectful on bundle-valued lex modules:
injections with torsion-free cokernel are preserved, in particular
on subbundle arrows (cokernel injects into next term). Thus the
general lexification criterion applies.
-/

public section

namespace OAI.NumberTheory.BSD

open ShaFiniteness ShaFiniteness.Stage AG

variable {S : LexChart} {A : AC} [A.Tensor]

theorem AC.Point.injective_map_of_lexact (P : A.Point)
    {X Y Z : A.C.Obj} {f : X ⟶ₒ Y} {g : Y ⟶ₒ Z}
    (hy : TF Y) (hz : TF Z) (h : f.LExact g) :
    Function.Injective (P.F.map f) :=
  (P.map_short_tf hy (hz.sub g.range) (g := g.toRange)
    ⟨h.1, h.exact.range.trans g.ker_toRange.symm, g.toRange_surjective⟩).injective

namespace BLex

variable (F : BLex S A) (P : A.Point)

theorem respectful : F.over.Respectful P.F where
  injective U V _ hf := by
    obtain ⟨W,_,s⟩ := hf.coker
    exact P.injective_map_of_lexact (F.free _) (F.free _)
      (F.over.map_ses U V (.ofVB W) s)
  short U V W ha _ _ s := P.map_short_tf (F.free _) (F.free _) (ha.map_ses U V W s)

theorem canRed_iff :
    F.CanRed P ↔ F.over.GoodLexification P.F := by
  constructor
  · intro h
    refine ⟨h.lexifies, fun U => ?_, fun U ha => ?_⟩
    · rw [← F.compare_link P]
      exact (h.injective U).comp (P.link (F.obj U)).iso.injective
    · rw [← F.compare_link P]
      exact (h.bijective U ha).comp (P.link (F.obj U)).iso.bijective
  · exact fun h => ⟨h.lexifies,
      fun U => (h.injective U).comp (P.link (F.obj U)).iso.symm.injective,
      fun U ha => (h.bijective U ha).comp (P.link (F.obj U)).iso.symm.bijective⟩

end BLex

theorem lexRedProof [stage.GradeAPI] [stage.SetupAPI] [LexCogenAPI] [LexSiteAPI] :
    LexRedAPI where
  good F P _ h :=
    ⟨(F.canRed_iff P).mpr ((F.respectful P).goodLexification h.hasGood),
     (F.respectful P).good_lexify h⟩
  specCut_eq {E} _ _ _ F P _ _ W hw h :=
    F.specCut_eq_of_cogen P ((IsGrid.diagonal_add hw).cogen E) (fun V => by
      have d := h (D := V.val - W) V.property
      rw [add_sub_cancel] at d
      exact d)
  propagate {E} _ _ _ F P _ _ W hr hw h :=
    hr.propagate ((IsGrid.diagonal_add hw).cogen E) (fun V => by
      have d := h (D := V.val - W) V.property
      rw [add_sub_cancel] at d
      exact d)

end OAI.NumberTheory.BSD
