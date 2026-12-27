module
public import OAI.NumberTheory.BirchSwinnertonDyer.BSD.P4.EdgeWalk
public import OAI.NumberTheory.BirchSwinnertonDyer.BSD.P4.Sense.White
public import OAI.NumberTheory.BirchSwinnertonDyer.BSD.P4.Sem
public import OAI.NumberTheory.BirchSwinnertonDyer.BSD.P4.WAtom.Macro
public import OAI.NumberTheory.BirchSwinnertonDyer.BSD.P4.Sense.Walk
public import OAI.NumberTheory.BirchSwinnertonDyer.BSD.P4.Lagoon

/-! # Going for a scalar walk -/

public section

namespace OAI.NumberTheory.BirchSwinnertonDyer.BSD.P4.Sense
open P2 P3 SharedCat _root_.CategoryTheory CategoryTheory
open LegTwist

variable {I : Type} {p : Nat.Primes} {A : Primary} {x y : I}
variable {cx cy : ℝ} {E : Cut Seam} {P : Pole}

lemma paid_plain (P : Cut Pole) (t t' : SBase p I) :
    plain t + STw.ofTT p (WAtom.tran A x y cx cy E true P.val).cost ≤ plain t' ↔
      t + (SBase.ordPin p x P).val ≤ t' := by
  rw [WAtom.cost_tran, ite_eq_left rfl]
  rw [STw.ofTT_unary]
  change (plain t + plain (SBase.ordPin p x P).val : STw p I) ≤ plain t' ↔ _
  rw [← map_add, plain_le_plain]

variable [Finite I] [LinearOrder I]
variable {R : Realization} [R.World] (S : Sense R p I)
variable {ps : List (Cut (SBase p I))}

lemma go_walk
    (ne : x ≠ y) (hf : Forward E.val cx cy) (hp : Pays A E.val true P)
    (hk : S.Killed (shallow ps) (edgeCut x y E))
    (mx : S.Moored (shallow ps) x) (my : S.Moored (shallow ps) y) :
    S.Walk x y E ps (A.job p .toX cx cy) (SBase.ordPin p x ⟨P,hp.nonneg⟩) :=
  ⟨hp.walkable p ne (hp.compact E.property) hf,hk.wade mx my⟩

end OAI.NumberTheory.BirchSwinnertonDyer.BSD.P4.Sense
