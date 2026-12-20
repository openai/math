module
public import OAI.NumberTheory.BSD.RADCOM.C12.Diagonal.Diary
public import OAI.NumberTheory.BSD.RADCOM.Pencil.Core
public import OAI.NumberTheory.BSD.RADCOM.Pencil.Family.API
public import OAI.NumberTheory.BSD.RADCOM.C06.QGram.API

import OAI.NumberTheory.BSD.RADCOM.C12.Diagonal.Space
import OAI.NumberTheory.BSD.RADCOM.C12.Diagonal.Change

namespace OAI.NumberTheory.BSD.RADCOM.C12.Desk
open Eul

variable [Pen.Laws] [Pen.FamilyService] [GramTheory]

lemma result {T : Tower} {W : Coh} [T.Laws]
    [W.Metric] [W.Strict] [W.TensorCompat] [W.Linear KB] (y : Desk T W) :
    ∃ D : Diary T W y.Y, D.Laws := by
  obtain ⟨r⟩ := y.exists_realization
  refine ⟨⟨r.L,r.vec,y.Diagonal⟩, ?_⟩
  exact {
    based := Diagonal.based
    H := r.gram
    off := r.off
    degree_unit := r.unit
    degree_sum := r.pair_sum
    semi := Diagonal.semi
    semi_E := Diagonal.semi_E
    unary := y.unary
    of_one := y.diagonal_one
    iso f i g e := ((y.transform_self (Diagonal.based f)).iso i g e).diagonal f
    vec_iso f i g e := r.clip_all ((y.transform_self (Diagonal.based f)).iso i g e) f e
    prod := Diagonal.prod
    vec_prod_left f g d _ h :=
      (r.clip (y.transform_left (Diagonal.based f) (Diagonal.based g) d)
        (Diagonal.prod f g d) h).symm
    vec_prod_right f g d _ h :=
      (r.clip (y.transform_right (Diagonal.based f) (Diagonal.based g) d)
        (Diagonal.prod f g d) h).symm
    slice f s := (y.transform_slice (Diagonal.based f) s).diagonal f
    vec_slice f s := r.clip (y.transform_slice (Diagonal.based f) s) f
    ren f c i := (y.transform_ren (Diagonal.based f) c i).diagonal f
    vec_ren f c i := r.ren (y.transform_ren (Diagonal.based f) c i) f
    pull f a b c d := (y.transform_pull (Diagonal.based f) a b c d).diagonal f
    vec_pull f a b c d := r.push (y.transform_pull (Diagonal.based f) a b c d) f
    changeCurve {F i e f g} h hi hc d p := by
      let l : y.Travel := ⟨F,h,i,hi,e,hc,d⟩
      obtain ⟨J,j,c⟩ := l.coker p
      have m := l.transform j c
      exact ⟨J, m.diagonal l.diag, c.supp.trans l.supp, c,
        r.row_smul m l.diag (Edge.row_b l.disj _)⟩
  }

public theorem theorem_diagonal : DiagonalTheory where
  diary h := result ⟨_,h⟩

end OAI.NumberTheory.BSD.RADCOM.C12.Desk
