module
public import OAI.NumberTheory.BirchSwinnertonDyer.BSD.P4.Path
public import OAI.NumberTheory.BirchSwinnertonDyer.BSD.P2.Fan
public import OAI.NumberTheory.BirchSwinnertonDyer.BSD.P3.Refinement.SenseTxn
public import OAI.NumberTheory.BirchSwinnertonDyer.BSD.P4.Sense.BaseTxn

import OAI.NumberTheory.BirchSwinnertonDyer.BSD.Quot
import OAI.NumberTheory.BirchSwinnertonDyer.BSD.P2.Slot
import OAI.NumberTheory.BirchSwinnertonDyer.BSD.P4.Sense.Flex

/-!
# Chaining comparisons from a wire to a sensor
-/

noncomputable section

namespace OAI.NumberTheory.BirchSwinnertonDyer

open _root_.CategoryTheory CategoryTheory

namespace BSD.P3.Through

open SharedCat P2

variable {I : Type} [Finite I]
variable {T : Type*} [AddCommGroup T] [Preorder T] [IsOrderedAddMonoid T]
variable {C D : Type*} [Category* C] [Preadditive C] [Category* D] [Abelian D]
variable {W : Pole ⥤ C} {X : Sh I T D} {F : C ⥤ D} {τ σ : TMap Pole T}

private def recast (H : Through F τ W X) (e : τ = σ) : Through F σ W X := e ▸ H

private lemma recast_pt [HasVectors C] [HasVectors D] [Vec.Push F]
    (H : Through F τ W X) (e : τ = σ) (a v) :
    (H.recast e).pt a v = H.pt a v := by
  subst σ
  rfl

private lemma Rel.recast {d k} {f : Sat W W d} {g : Sat X X k} {H : Through F τ W X}
    (h : H.Rel f g) (e : τ = σ) : (H.recast e).Rel f g := by
  subst σ
  exact h

end BSD.P3.Through

namespace BSD.P4.Sense
open SharedCat P2 P3 Log

variable {R : Realization} [R.World] {p : Nat.Primes} (S : Sense R p Unit)

private abbrev A := (R.refine p).agreeTxn S.n S.B
private abbrev W := R.wireTxn (p.val ^ S.n) S.B.ord () (x := S.dir) rfl

private lemma agree_desc (c) :
    S.A.Descends [c] [(Twist.ordMap (RefinedPole p)).cut c] := by
  let U := R.framem (p.val ^ S.n)
  exact S.A.descends (Twist.ordMap_rays _)
    (U.isSheaf S.B.ord).toIsWeak (S.fplus.isSheaf S.B).toIsWeak (U.isPMat _).conc_high
    ((U.frame_min S.B.ord).regular_single (U.isSheaf _) _)
    ((S.fplus.frame_min S.B).regular_single (S.fplus.isSheaf _) _) (fun _ => Iff.rfl)

private abbrev onBase (p : Nat.Primes) : TMap Pole (SBase p Unit) :=
  (TMap.ofHom (Twist.unaryHom ())).trans (Twist.ordMap (RefinedPole p))

omit [R.World] in
private lemma recast_W :
    (Twist.spotMap R.ref ()).trans (Twist.ordMap (RefinedPole p)) = onBase p :=
  TMap.ext fun a => congrArg (Twist.ordMap (RefinedPole p)) (Twist.spotMap_unit R.ref a)

private def temp :
    Through (Obj.toReps S.breezeOver)
      ((Twist.spotMap R.ref ()).trans (Twist.ordMap (RefinedPole p)))
      (R.sWire S.dir) S.mat :=
  S.W.trans S.A (fun _ => S.agree_desc _)

private def before :
    Through (Obj.toReps S.breezeOver) (onBase p) (R.sWire S.dir) S.mat :=
  S.temp.recast recast_W

private lemma before_pt (a v) :
    S.before.pt a v = S.A.pt (S.W.pt a v) := by
  rw [before,Through.recast_pt]
  let push : Vec.Push (Obj.toReps S.breezeOver) := inferInstance
  refine S.W.trans_pt_of_push S.A (fun _ => S.agree_desc _) a v (inst := push) ?_
  let f := R.wireOver (p.val ^ S.n) S.B.ord () (x := S.dir) rfl
  exact (Obj.vec_change_reps ((R.refine p).agreeOver S.n S.B) (v.push f)).symm

variable {d : Pole} (f : R.OSat S.dir d)
variable {e : SBase p Unit} (g : Sat S.mat S.mat e)

private lemma before_rel
    (h : S.A.Rel S.A (R.fan f (p.val ^ S.n) S.B.ord ()) g) :
    S.before.Rel f g := by
  apply Through.Rel.recast (H := S.temp)
  exact (R.fan_wire f (p.val ^ S.n) rfl).trans (fun _ => S.agree_desc _) h

private lemma base_desc (c : Cut Pole) :
    S.baseTxn.Descends [(onBase p).cut c] [(LegTwist.slice 0).cut ((onBase p).cut c)] := by
  exact S.baseTxn.descends (STw.slice_rays p 0)
    (S.fplus.isSheaf S.B).toIsWeak (S.isPMat 1).toIsWeak (S.fplus.isPMat _).conc_high
    ((S.fplus.frame_min S.B).regular_single (S.fplus.isSheaf _) _)
    (QSlot.regular_singleton.mpr (S.reg _ _)) (fun _ => Iff.rfl)

public noncomputable def breezeCore :
    Through (Obj.toReps S.breezeOver) (TMap.ofHom (STw.path p))
      (R.sWire S.dir) (S.X 1) :=
  S.before.trans S.baseTxn S.base_desc

public lemma breezeCore_pt (a v) :
    S.breezeCore.pt a v =
      S.basePt (((R.refine p).agreeTxn S.n S.B).pt
        ((R.wireTxn (p.val ^ S.n) S.B.ord () rfl).pt a v)) := by
  change _ = S.basePt (S.A.pt (S.W.pt a v))
  rw [← before_pt]
  let := Vec.pushId (Obj S.P)
  let push : Vec.Push (Obj.toReps S.breezeOver) := inferInstance
  exact S.before.trans_pt_of_push S.baseTxn S.base_desc a v (inst := push) rfl

public lemma breezeCore_rel
    (h : ((R.refine p).agreeTxn S.n S.B).Rel ((R.refine p).agreeTxn S.n S.B)
      (R.fan f (p.val ^ S.n) S.B.ord ()) g)
    {d'} (k : Sat (S.X 1) (S.X 1) d')
    (h' : S.baseTxn.Rel S.baseTxn g k) :
    S.breezeCore.Rel f k :=
  (S.before_rel f g h).trans S.base_desc h'

end BSD.P4.Sense

end OAI.NumberTheory.BirchSwinnertonDyer
