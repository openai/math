module

public import OAI.NumberTheory.Langlands.ArithmeticShtukas.Yard.Passage.Batik
import OAI.NumberTheory.Langlands.Cloud.Standing

/-!
# Spectator colors
-/

@[expose] public section

noncomputable section

namespace OAI.NumberTheory.Langlands.ArithmeticShtukas.Yard
open Filter LatticeModifications
open scoped Ac
open Coat Cloud
variable [Wires.ExtensionKit.{0,0}]

namespace Passage
variable (q : Passage)

lemma east (w : Height) (X Z : q.N) (p) :
    q.redirect w (X ⊗ₒ Z) ((q.D.socket w).rcyl Z p) =
      (q.D'.socket w).rcyl (q.img Z) (q.redirect w X p) := by
  refine ((q.emb.standing Z).tintWash_rcyl p).trans ?_
  erw [AF.map_aid, Mor.aid_push]
  rfl
namespace Ribbon
variable {q} {X Y Z : q.N} {X' Y' Z' : q.N'}
variable (a : q.Ribbon X X') (b : q.Ribbon Y Y') (c : q.Ribbon Z Z')

variable (w : Height)

lemma dye_east (p) :
    (a.weave (q.straight Z)).dye w ((q.D.socket w).rcyl Z p) =
      (q.D'.socket w).rcyl (q.img Z) (a.dye w p) := by
  rw [dye, east, dye]
  change _ = (q.D'.socket w).rcyl _ (((q.eye' w).eval.map _).push _)
  erw [(q.D'.socket w).rcyl_push, Active.wr_passive]
  rfl

lemma dye_finite {ι : Type*} (s : Finset ι) (p) :
    a.dye w (s.sup p) = s.sup (fun i => a.dye w (p i)) := by
  classical
  induction s using Finset.induction_on with
  | empty => simpa only [Finset.sup_empty] using a.dye_bot w
  | insert i s _ ih => rw [Finset.sup_insert, Finset.sup_insert, dye_sup, ih]

end Ribbon
end Passage
end OAI.NumberTheory.Langlands.ArithmeticShtukas.Yard
