module

public import OAI.NumberTheory.Langlands.ArithmeticIntersections.Arith.UI
public import OAI.NumberTheory.Langlands.ArithmeticIntersections.Arith.BundleCat
public import OAI.NumberTheory.Langlands.ArithmeticIntersections.Arith.Measured
public import OAI.NumberTheory.Langlands.UFrame.SeqCat
public import OAI.NumberTheory.Langlands.FullSub.FullPre

/-!
# Category of admissible families

Given closure under sum and tensor, which will follow from ordinary slope
convolution. Also generic sequence category `GSeq` (no hypotheses).
-/

@[expose] public section

noncomputable section

namespace OAI.NumberTheory.Langlands.ArithmeticIntersections.Arith

open scoped Ac

variable {I : Type} {U : UFrame I} {R : I → Arith}

abbrev GSeq (U : UFrame I) (R : I → Arith) := U.SeqCat fun i => (R i).G

structure UIClosed (U : UFrame I) (R : I → Arith) : Prop where
  zero : UI U (R := R) (fun _ => 0)
  unit : UI U (fun i => (R i).unit)
  bip {A B : ∀ i, (R i).Bundle} :
    UI U A → UI U B → UI U (fun i => (A i).bip (B i))
  tensor {A B : ∀ i, (R i).Bundle} :
    UI U A → UI U B → UI U (fun i => (A i).tensor (B i))

@[instance_reducible]
def UIClosed.sub (h : UIClosed U R) : FullSub (Ac.pi fun i => (R i).B) where
  mem X := UI U X
  zero := h.zero
  add := h.bip

instance (h : UIClosed U R) : h.sub.MulClosed := ⟨h.tensor⟩

instance (h : UIClosed U R) : h.sub.UnitClosed := ⟨h.unit⟩

abbrev UISeq (h : UIClosed U R) := h.sub.cat

namespace UISeq

variable {h : UIClosed U R}

@[instance_reducible]
def of {A : ∀ i, (R i).Bundle} (h : UIClosed U R) (u : UI U A) : UISeq h := ⟨A,u⟩

@[instance_reducible]
def bd (A : UISeq h) (i : I) : (R i).Bundle := A.1 i

def mor (A B : UISeq h) (f : ∀ i, Mor (bd A i).obj (bd B i).obj) : Mor A B :=
  Ac.piMor (X := A.1) (Y := B.1) f

theorem ui (A : UISeq h) : UI U (bd A) := A.2

end UISeq

@[instance_reducible]
def UIClosed.genT (h : UIClosed U R) : TFun (UISeq h) (GSeq U R) :=
  (U.seqSub _).liftT (h.sub.preT (TFun.piMap fun i => (R i).genT))
    fun A => (UISeq.ui A).rank

@[instance_reducible]
def UI.gen {A : ∀ i, (R i).Bundle} (u : UI U A) : GSeq U R := ⟨fun i => (A i).gen, u.rank⟩

end OAI.NumberTheory.Langlands.ArithmeticIntersections.Arith
