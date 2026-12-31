module

public import OAI.NumberTheory.Langlands.ArithmeticShtukas.Yard.Passage.Loom
public import OAI.NumberTheory.Langlands.ArithmeticShtukas.Yard.Weft

/-!
# Dyeing receipt layers
-/

@[expose] public section

noncomputable section

namespace OAI.NumberTheory.Langlands.ArithmeticShtukas.Yard
open Filter LatticeModifications
open scoped Ac
open Coat Cloud
variable [Wires.ExtensionKit.{0,0}]
namespace Courier
open Passage Passage.Ribbon PIT Supply
variable (q : Courier)

variable (w : Height)

abbrev wetCoin (D : Tokens) := q.one.forward (q.row D)

lemma dye_signed (A D H : Tokens) g p p' (h : (q.row A).dye w p = p') :
    (q.row H).dye w (((q.eye w).map (addCoin q.R A D H g)).push p) =
      ((q.eye' w).map (addCoin q.R' A D H (q.wetCoin D g))).push p' :=
  h ▸ (q.sews_coin A D H (q.one.sews_forward _ g)).push w p

lemma dye_atom (t : Atom q.N Grade) (A : Tokens) p p'
    (h : (q.row A).dye w p = p') :
    (q.part t).dye w (((q.eye w).eval.map (bias q.R _ (deg A) t.g)).push
      ((q.D.socket w).rcyl t.aux p)) =
      ((q.eye' w).eval.map (bias q.R' _ (deg A) t.g)).push
        ((q.D'.socket w).rcyl (q.img t.aux) p') := by
  exact ((q.lines_bias t.aux (deg A) t.g).active.push w _).trans <|
    congrArg _ (h ▸ (q.row A).dye_east w _)


lemma wet_mint (D : Tokens) g (h : Turned (B := q.D.B) g ∨ D = ∅ ∧ g.IsIso) :
    Turned (B := q.D'.B) (q.wetCoin D g) ∨ D = ∅ ∧ (q.wetCoin D g).IsIso := by
  have s := q.one.sews_forward (q.row D) g
  exact h.imp s.turned (And.imp_right s.iso)

lemma dye_packet (p : q.PP)
    (u : ∀ i, Sb ((q.eye w).eval ((p.term i).val q.R)))
    (v : ∀ i, Sb ((q.eye' w).eval (((q.pkt p).term i).val q.R')))
    (h : ∀ i, (q.part (p.term i)).dye w (u i) = v i) :
    (q.spool p).dye w (Finset.univ.sup fun i =>
      ((q.eye w).eval.map (p.incl q.R i)).push (u i)) =
      Finset.univ.sup fun i => ((q.eye' w).eval.map ((q.pkt p).incl q.R' i)).push (v i) := by
  rw [dye_finite]
  refine congrArg _ (funext fun i => ?_)
  exact ((q.lines_incl p i).active.push w (u i)).trans (congrArg _ (h i))

end Courier
end OAI.NumberTheory.Langlands.ArithmeticShtukas.Yard
