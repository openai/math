module
public import OAI.NumberTheory.BirchSwinnertonDyer.BSD.P4.ScalarDef
public import OAI.NumberTheory.BirchSwinnertonDyer.BSD.P3.Refinement.SenseTxn
public import OAI.NumberTheory.BirchSwinnertonDyer.BSD.P4.Sense.BaseTxn

@[expose] public noncomputable section

namespace OAI.NumberTheory.BirchSwinnertonDyer

namespace BSD

open _root_.CategoryTheory CategoryTheory Limits Filter P2 SharedCat

variable {I J K : Type*} [Finite I] [LinearOrder I] [Finite J] [LinearOrder J]
variable [Finite K] [LinearOrder K]
variable {T : Type*} [AddCommGroup T] [Preorder T] [IsOrderedAddMonoid T]
variable {U : Type*} [AddCommGroup U] [Preorder U] [IsOrderedAddMonoid U]
variable {V : Type*} [AddCommGroup V] [Preorder V] [IsOrderedAddMonoid V]
variable {C D E : Type*} [Category* C] [Category* D] [Category* E]
variable [Abelian C] [Abelian D] [Abelian E]

variable [HasVectors C] [HasVectors D] [HasVectors E]

namespace P2.Txn

variable {X : Sh I T C} {Y : Sh J U D} {Z : Sh K V D}
variable {F : C ⥤ D} {τ : TMap T U} {σ : TMap U V}

/-- Compose with a transaction along identity coefficients, returning
a transaction with specified resulting twist map. -/
def appendId (f : Txn F τ X Y) (g : Txn (𝟭 D) σ Y Z) (r : TMap T V) (er : r = τ.trans σ) :
    Txn F r X Z :=
  er.symm ▸ f.trans g

attribute [local instance] Vec.pushId

lemma pt_appendId [Vec.Push F] (f : Txn F τ X Y) (g : Txn (𝟭 D) σ Y Z)
    (r : TMap T V) (er : r = τ.trans σ) (x : Pt X) :
    (f.appendId g r er).pt x = g.pt (f.pt x) := by
  subst r
  exact f.pt_trans g x

end P2.Txn
end BSD

namespace BSD.P4.Sonde

open P2 P3 Log SharedCat _root_.CategoryTheory CategoryTheory

variable {R : Realization} [R.World]
variable {α I : Type} [Finite I] [LinearOrder I] {b : Budget α} {B : α → AxBlock ℝ I}
variable (s : Sonde R b B)

def beforeBase :
    Txn (Obj.change s.change)
      ((Twist.evalMap b.u s.i).trans (Twist.ordMap (RefinedPole s.p)))
      (Plain R b B) s.sense.mat :=
  (R.refine s.p).senseTxn b (fun i => (B i).map phy) s.n s.i

def scalarTestImpl : s.ScalarTest :=
  s.beforeBase.appendId s.sense.baseTxn _ rfl

attribute [local instance] Vec.pushId

lemma pt_beforeBase (x : Pt (Plain R b B)) :
    s.beforeBase.pt x =
      (((R.refine s.p).senseTxn b (fun i => (B i).map phy) s.n s.i).pt x : _) := rfl

lemma pt_scalarTestImpl (x : Pt (Plain R b B)) :
    s.scalarTestImpl.pt x =
      s.sense.basePt (((R.refine s.p).senseTxn b (fun i => (B i).map phy) s.n s.i).pt x) := by
  rw [← s.pt_beforeBase, scalarTestImpl]
  exact s.beforeBase.pt_appendId s.sense.baseTxn _ rfl x

end BSD.P4.Sonde

end OAI.NumberTheory.BirchSwinnertonDyer
