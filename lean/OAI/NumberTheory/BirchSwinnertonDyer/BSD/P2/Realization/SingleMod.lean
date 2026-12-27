module
public import OAI.NumberTheory.BirchSwinnertonDyer.BSD.P2.Realization.Single
public import OAI.NumberTheory.BirchSwinnertonDyer.BSD.ThroughReps
public import OAI.NumberTheory.BirchSwinnertonDyer.BSD.P2.Realization.Reduce
import OAI.NumberTheory.BirchSwinnertonDyer.BSD.Quot
import OAI.NumberTheory.BirchSwinnertonDyer.BSD.P2.Slot
public import OAI.NumberTheory.BirchSwinnertonDyer.BSD.ControlVector

/-!
# Unary comparison at a finite level
-/

namespace OAI.NumberTheory.BirchSwinnertonDyer.BSD.P2.Realization
open SharedCat P3

variable (R : Realization) [R.World]


private lemma descend {I : Type} [Finite I] [LinearOrder I] (B : AxBlock ℝ I)
    (m : ℕ) [NeZero m] (c) :
    (R.reduceTxn m B).Descends [c] [c] := by
  let W := R.frame
  let V := R.framem m
  exact Txn.descends _ (.id _)
    (W.isSheaf B).toIsWeak (V.isSheaf B).toIsWeak (W.isPMat B).conc_high
    ((W.frame_min B).regular_single (W.isSheaf B) _)
    ((V.frame_min B).regular_single (V.isSheaf B) _) (fun _ => Iff.rfl)

/-- The unary wire identifies with sections on a single axis at a finite level. -/
public noncomputable def singleTxnMod (x : ℝ) (m : ℕ) [NeZero m] :
    Through (Obj.toReps (R.reduceOver m {x})) (TMap.ofHom (Twist.unaryHom ()))
      (R.sWire x) ((R.framem m).mat (.single x)) :=
  (R.singleTxn x).trans (R.reduceTxn m (.single x)) (fun _ => R.descend (.single x) m _)

public theorem singleTxnMod_pt (x) (m : ℕ) [NeZero m] (p v) :
    (R.singleTxnMod x m).pt p v =
      (R.reduceTxn m (.single x)).pt ((R.singleTxn x).pt p v) := by
  unfold singleTxnMod
  let push : Vec.Push (Obj.toReps (R.reduceOver m {x})) := inferInstance
  refine (R.singleTxn x).trans_pt_of_push (R.reduceTxn m (.single x)) (fun _ => R.descend (.single x) m _) p v
    (inst := push) ?_
  exact (Obj.vec_change_reps _ v).symm

end OAI.NumberTheory.BirchSwinnertonDyer.BSD.P2.Realization
