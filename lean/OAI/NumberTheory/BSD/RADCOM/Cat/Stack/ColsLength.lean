module
public import OAI.NumberTheory.BSD.RADCOM.Cat.Stack.ColsBasic
public import OAI.NumberTheory.BSD.RADCOM.Cat.Stack.Length

/-! Lengths for columns. -/

@[expose] public section
set_option autoImplicit false
noncomputable section

namespace OAI.NumberTheory.BSD.RADCOM.Sheet
variable {C : Sheet}
open scoped Classical


open OAI.NumberTheory.HeckeWeil.AR

theorem Ob.charge_cols (X : C.Ob) (ι : Type*) [Finite ι] (q : C.Charge) :
    q.obj (X.cols ι) = Nat.card ι * q.obj X := by
  let := Fintype.ofFinite ι
  simpa only [colsStack_total,colsStack_part,Finset.sum_const,nsmul_eq_mul,Finset.card_univ,
    Nat.card_eq_fintype_card] using (X.colsStack ι).charge_total q

theorem Arr.charge_cols (f : C.Arr) (ι : Type*) [Finite ι] (q : C.Charge) :
    q.arr (f.cols ι) = Nat.card ι * q.arr f := by
  let := Fintype.ofFinite ι
  unfold cols Ob.colsMap
  rw [Stack.charge_diag, Finset.sum_const, nsmul_eq_mul, Finset.card_univ,
    Nat.card_eq_fintype_card]
  exact fun _ => ⟨rfl,rfl⟩

variable [C.Length]

theorem Ob.rk_cols (X : C.Ob) (ι : Type*) [Finite ι] :
    (X.cols ι).rk = Nat.card ι * X.rk :=
  X.charge_cols ι (Length.charge C)

theorem Arr.len_cols (f : C.Arr) (ι : Type*) [Finite ι] :
    len (f.cols ι) = Nat.card ι * len f :=
  f.charge_cols ι (Length.charge C)

end OAI.NumberTheory.BSD.RADCOM.Sheet
