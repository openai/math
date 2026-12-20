module

public import OAI.NumberTheory.BSD.RADCOM.C04.Slot.FlowCutDefs
public import OAI.NumberTheory.BSD.RADCOM.Cat.Diagram.Basic

public section

namespace OAI.NumberTheory.BSD.RADCOM.Sheet.Table

attribute [wt] Valid.tape Valid.slot

section
variable {C : Sheet} (F : C.RF) {ι : Type*} [Finite ι]

@[wt] theorem src_joint (A : ι → Box) (w) :
    (F.joint A w).src = F.T w := (F.joint_on ..).src
@[wt] theorem tgt_joint (A : ι → Box) (w) :
    (F.joint A w).tgt = (F.slots A w).total := (F.joint_on ..).tgt
@[wt] theorem src_jointRes (B) (A : ι → Box) (w) :
    (F.jointRes B A w).src = F.S B w := (F.jointRes_on ..).src
@[wt] theorem tgt_jointRes (B) (A : ι → Box) (w) :
    (F.jointRes B A w).tgt = (F.slots A w).total := (F.jointRes_on ..).tgt
end

section
variable {W : Coh} [W.Here] (F : W.C.RF)

@[wt] theorem src_cross (p : Nat.Primes) (d) (B A : Box) (w) :
    (F.cross p d B A w).src = (W.place p).red d (F.S B w) := (F.cross_on ..).src
@[wt] theorem tgt_cross (p : Nat.Primes) (d) (B A : Box) (w) :
    (F.cross p d B A w).tgt = (W.place p).red d (F.S A w) := (F.cross_on ..).tgt
end


attribute [wt_fwd] RadialLaws.valid RFLaws.valid IsFlow.valid IsFlow.bundle
  FlowsIn.toIsFlow Stable.reg IsTape.toRadialLaws IsTape.bundle BaseRF.toRFLaws
  BaseRF.bundle PeriodRF.toBaseRF SharpRF.toPeriodRF WeakRF.toSharpRF IsRF.toWeakRF
  IsCross.on IsHom.on IsCut.le

end OAI.NumberTheory.BSD.RADCOM.Sheet.Table
