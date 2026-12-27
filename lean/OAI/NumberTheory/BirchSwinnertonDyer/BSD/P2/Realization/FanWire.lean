module
public import OAI.NumberTheory.BirchSwinnertonDyer.BSD.P2.Realization.SingleMod
public import OAI.NumberTheory.BirchSwinnertonDyer.BSD.P2.Spot
public import OAI.NumberTheory.BirchSwinnertonDyer.BSD.P2.MatrixTransport
import OAI.NumberTheory.BirchSwinnertonDyer.BSD.Quot
import OAI.NumberTheory.BirchSwinnertonDyer.BSD.P2.Slot

/-!
# Unary comparison at a spot in a matrix block
-/

@[expose] public noncomputable section

namespace OAI.NumberTheory.BirchSwinnertonDyer.BSD.P2.Realization
open _root_.CategoryTheory CategoryTheory SharedCat Log P3 AxBlock

variable (R : Realization) {x : ℝ} (m : ℕ) [NeZero m]
variable {I J : Type}

/-- Change from the coefficient system of the wire on `x` to that of
the matrix on block `B` at level `m`. -/
abbrev wireOver (B : AxBlock ℝ I) (i : I) (hi : B.k i = x) :
    RawOver (R.palette {x}) ⥤ RawOver (R.paletteMod m B.s) :=
  RawOver.baseChange (R.reduce m)
    (fun _ h => (R.paletteMod m).mono (single_sub hi).subset (R.reduceHom_supported m {x} _ h))

variable [R.World] [Finite I] [LinearOrder I] [Finite J] [LinearOrder J]

theorem grow_descendsm {B : AxBlock ℝ I} {B' : AxBlock ℝ J}
    (e : I ↪ J) (h : B.Sub e B') (c) :
    ((R.framem m).grow e h).Descends [c] [(Twist.inflateMap R.ref e).cut c] := by
  let W := R.framem m
  exact Txn.descends _ (Twist.inflateMap_rays _ _ _)
    (W.isSheaf B).toIsWeak (W.isSheaf B').toIsWeak (W.isPMat B).conc_high
    ((W.frame_min B).regular_single (W.isSheaf B) _)
    ((W.frame_min B').regular_single (W.isSheaf B') _) (fun _ => Iff.rfl)

variable (B : AxBlock ℝ I) (i : I) (hi : B.k i = x)

/-- Compare the wire to finite-level sections as a single pole varies
in an otherwise-reference rectangle. -/
def wireTxn :
    Through (Obj.toReps (R.wireOver m B i hi)) (Twist.spotMap R.ref i)
      (R.sWire x) ((R.framem m).mat B) :=
  (R.singleTxnMod x m).trans ((R.framem m).grow (spot i) (single_sub hi))
    (fun _ => R.grow_descendsm m _ _ _)

theorem wireTxn_pt (p v) :
    (R.wireTxn m B i hi).pt p v =
      ((R.framem m).grow (spot i) (single_sub hi)).pt ((R.singleTxnMod x m).pt p v) := by
  unfold wireTxn
  let push : Vec.Push (Obj.toReps (R.wireOver m B i hi)) := inferInstance
  refine (R.singleTxnMod x m).trans_pt_of_push
    ((R.framem m).grow (spot i) (single_sub hi)) (fun _ => R.grow_descendsm m _ _ _) p v
    (inst := push) ?_
  let F := RawOver.enlarge ((R.paletteMod m).mono (single_sub hi).subset)
  exact (Obj.vec_change_reps F (Vec.push (R.reduceOver m {x}) v)).symm

end OAI.NumberTheory.BirchSwinnertonDyer.BSD.P2.Realization
