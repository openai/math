module

public import OAI.NumberTheory.Langlands.AG.ChowFlat
public import OAI.NumberTheory.Langlands.AG.Op.Post
public import OAI.NumberTheory.Langlands.AG.Cancel
public import OAI.NumberTheory.Langlands.AG.ProjLine.Basic

/-!
# Bivariant face restrictions
-/

@[expose] public section

noncomputable section

open CategoryTheory CategoryTheory.Limits

namespace OAI.NumberTheory.Langlands.AG

namespace ProjLine

variable {k : Type} [Field k] [ChowBM k] [Biv (Space k)] [Orientation k]
variable {X Y : Space k}

/-- Operation cutting out the ith face. -/
def faceOp (X : Space k) (i : Fin 2) : Op (face X i) :=
  (flatOp (π X)).divide (face_π X i) (Op.unit X)

end ProjLine

open ProjLine

variable (k : Type) [Field k] [ChowBM k] [Biv (Space k)] [Orientation k]

/-- Projective line API. -/
class ProjLineAPI : Prop where
  projLine_smooth (X : Space k) : BSmooth (π X) 1
  projLine_proper (X : Space k) : BProper (π X)
  faceOp_c1 (X : Space k) (i : Fin 2) :
    (faceOp X i).post (face X i) (Category.comp_id _) = c1 (O1 X)

export ProjLineAPI (projLine_smooth projLine_proper faceOp_c1)

namespace ProjLine

variable {k} [ProjLineAPI k] {X Y : Space k}

instance [Good X] : Good (ProjLine X) := (projLine_proper X).rep.source

lemma face_rep (X : Space k) (i : Fin 2) : BRep (face X i) :=
  (projLine_proper X).rep.of_section (face_π X i)

lemma face_proper [ProperCancel (Space k)] (X : Space k) (i : Fin 2) :
    BProper (face X i) :=
  BProper.of_comp (by rw [face_π]; exact .id _) (projLine_proper X).rep

lemma faceOp_eval [ProperCancel (Space k)] (X : Space k) [Good X]
    (i : Fin 2) (w : CH (ProjLine X)) :
    (faceOp X i).eval w = push (π X) ((c1 (O1 X)).eval w) := by
  rw [← faceOp_c1 X i, Op.post_eval _ (face_proper X i) (.id _),
    push_push_eq (face_proper X i) (projLine_proper X) (face_π X i), push_id]

variable [FlatAPI k]

lemma faceOp_degree (X : Space k) (i : Fin 2) : (faceOp X i).HasDegree 1 :=
  (projLine_smooth X).strong.divide_degree (face_rep X i) _ (Op.unit_degree X)

lemma then_faceOp (X : Space k) (i : Fin 2) :
    (flatOp (π X)).thenAs (faceOp X i) (face_π X i) = Op.unit X :=
  (projLine_smooth X).strong.then_divide (face_rep X i) _ _

lemma faceOp_base (f : X ⟶ Y) (i : Fin 2) :
    (faceOp Y i).base (face_pb f i) = faceOp X i := by
  rw [faceOp, (projLine_smooth Y).strong.divide_base (face_rep Y i)
    (face_π Y i) (pb f) (face_pb f i) (face_π X i) (.id_vert f),
    flatOp_base (projLine_smooth Y).flat, Op.unit_base]
  rfl

end ProjLine
end OAI.NumberTheory.Langlands.AG
