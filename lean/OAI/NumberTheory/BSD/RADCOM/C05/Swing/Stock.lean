module

public import OAI.NumberTheory.BSD.RADCOM.C05.Swing.Graph
public import OAI.NumberTheory.BSD.RADCOM.C05.Swing.Band

/-!
# Band induced by the degree on the hull

This will be the output in the swing theorem.
-/

@[expose] public section
noncomputable section

namespace OAI.NumberTheory.BSD.RADCOM.Orchard.Path.Hull
open Energy OAI.NumberTheory.HeckeWeil.AR

variable {B : Blocks} {v : Dims B} {O : Orchard v} {P : O.Path}
variable (H : P.Hull) (h : O.Basic)

/-- The degree datum. -/
def data : Deg H.L (Form v) where
  Reg := H.Regular
  deg := H.degree

lemma Best.ebase {H : P.Hull} (g : H.Best) : H.data.EBase where
  sup := Regular.sup g.toBasic
  inf := Regular.inf g.toBasic
  bot := H.regular_bot
  deg_bot := g.bot
  supermod := g.super
  top := H.regular_top

section
include h

lemma piece_sup (s : Finset O.Lane) :
    H.cut (O.piece s) = s.sup (fun a => H.cut (O.piece {a})) := by
  classical
  induction s using Finset.induction_on with
  | empty => rw [Finset.coe_empty, h.piece_empty, H.bot, Finset.sup_empty]
  | @insert a s _ ih =>
      rw [Finset.coe_insert, ← Set.singleton_union, h.piece_union,
        H.sup (P.named_piece _) (P.named_piece _), ih, Finset.sup_insert]

lemma len_piece (a : O.Lane) : len (H.cut (O.piece {a})) = O.w a :=
  (H.len_cut (P.named_piece _)).trans (h.path_r_piece P a)

end

/-- The blocks. -/
def blocks (h : O.Basic) : OAI.NumberTheory.ShaFiniteness.Blocks H.L O.Lane where
  block a := H.cut (O.piece {a})
  cover := by
    have := (H.piece_sup h Finset.univ).symm
    rw [Finset.coe_univ, h.piece_univ, H.top] at this
    simpa [Finset.sup_eq_iSup] using this
  mass := by
    rw [total, H.len_top h, ← h.weight_sum]
    exact Finset.sum_congr rfl (fun _ _ => H.len_piece h _)

/-- The band. -/
def band (h : O.Basic) : O.Band where
  L := H.L
  blocks := H.blocks h
  h := H.data

end OAI.NumberTheory.BSD.RADCOM.Orchard.Path.Hull
