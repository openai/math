module
public import OAI.NumberTheory.BirchSwinnertonDyer.BSD.Lower
public import OAI.NumberTheory.BirchSwinnertonDyer.BSD.P4.WOp.MacroAPI
import OAI.NumberTheory.BirchSwinnertonDyer.BSD.P4.Zone

/-!
# Passage by a transport gate with first-end fee

Package a crossing directed to the first end, with fee data.
Obtain a crew realizing the operation.
-/

@[expose] public noncomputable section

namespace OAI.NumberTheory.BirchSwinnertonDyer.BSD.P4.Sense
open P2 P3 SharedCat _root_.CategoryTheory CategoryTheory LegTwist
open scoped SharedCat.Cut

variable {I : Type}

structure Passage (I : Type) where
  A : Primary
  x : I
  y : I
  cx : ℝ
  cy : ℝ
  E : Cut Seam
  P : Pole
  ne : x ≠ y
  fw : Forward E.val cx cy
  pay : Pays A E.val true P

namespace Passage
variable (q : Passage I) (bg : Option (Wrd I)) (p : Nat.Primes)

abbrev cross : Crossing I := ⟨.atom (.plus q.A) (),q.x,q.y,q.ne,.toX,q.cx,q.cy⟩
abbrev fee := SBase.ordPin p q.x ⟨q.P,q.pay.nonneg⟩

abbrev op : WOp (q.cross.X.onRight bg) (q.cross.Y.onRight bg) :=
  (WAtom.tran q.A q.x q.y q.cx q.cy q.E true q.P).op.onRight bg

lemma cost : STw.ofTT p (q.op bg).cost = (STw.plainCut (q.fee p)).val := by
  change STw.ofTT p (((WAtom.tran q.A q.x q.y q.cx q.cy q.E true q.P).op.onRight bg).cost) = _
  simp only [WOp.cost_onRight,WAtom.op_eq,WOp.cost_atom,WAtom.cost_tran,_root_.ite_true,STw.ofTT_unary]
  rfl

lemma cost_nonneg : 0 ≤ STw.ofTT p (q.op bg).cost := by
  rw [q.cost]
  exact (STw.plainCut _).2

lemma walkable : q.cross.Paid q.E (q.fee p) :=
  q.pay.walkable p q.ne (q.pay.compact q.E.2) q.fw

lemma available : (q.op bg).Avail := by
  have h := WOp.tran_avail q.ne q.fw q.pay
  cases bg
  · exact h
  · exact h.right _

lemma single : (q.op bg).Single (.edge q.x q.y q.E) := by
  change ((WAtom.tran q.A q.x q.y q.cx q.cy q.E true q.P).op.onRight bg).Single _
  simp

lemma test (n) (g) :
    (q.op bg).testMat p n g =
      WW.rightMat q.cross.X q.cross.Y bg
        (((q.cross.rep p).clip n).act (g q.x / g q.y)) := by
  cases bg
  · rfl
  · next w => exact (q.op none).testMat_right p n g w

variable {p} [Finite I] [LinearOrder I] {R : Realization} [R.World]
variable (S : Sense R p I) {rs : List (Cut (STw p I))}

abbrev crew : S.Crew q.cross bg q.E (q.fee p) :=
  ((q.op bg).eval S (q.cross.seam p q.E)).relax (q.cost ..).le

lemma crew_onSlot (k : S.Restr (q.cross.seam p q.E) rs) :
    (q.crew bg S).onSlot k = ((q.op bg).eval S rs).relax (q.cost ..).le := by
  unfold Crew.onSlot crew
  rw [Sat.descend_relax]
  have ha : (q.op bg).Admits S (q.cross.seam p q.E) :=
    (q.single bg).admits ((q.available bg).ready S)
  exact congrArg (Sat.relax · (q.cost ..).le) (ha.descend k)

lemma pilots : Pilots (q.crew bg S) := by
  intro D le M h
  rw [Crew.restrict,crew_onSlot]
  refine Display.relax ?_ _
  have fit : (WZone.edge q.x q.y D).Fits (.edge q.x q.y q.E) :=
    WZone.fits_of_le (WZone.Under.edge le)
  have wf := (q.pay.restrict le).compact D.2
  refine ((q.available bg).ready S).display_zone ((q.single bg).fits fit) ⟨q.ne,wf⟩ ?_
  rintro g ⟨t,ht⟩
  rw [test]
  exact congrArg _ (h _ ht)

end Passage
end OAI.NumberTheory.BirchSwinnertonDyer.BSD.P4.Sense
