module
public import OAI.NumberTheory.BSD.RADCOM.C08.Split.Exact
public import OAI.NumberTheory.BSD.RADCOM.Cat.UP.LinkOps
public import OAI.NumberTheory.BSD.RADCOM.Cat.Length.MapDefs
public import OAI.NumberTheory.BSD.RADCOM.Cat.FreeUl

/-!
# Lifting finite measurements
-/

@[expose] public section
noncomputable section
namespace OAI.NumberTheory.BSD.RADCOM.Split
open Sheet

class LiftTask [UPTheory] : Prop where
  lift
    (C : Sheet) [C.Tensor] [C.Rectangle] [C.Length] [C.ProductLength] [C.Ab] [C.Complete]
    {ι : Type*} [Small.{1} ι] (U : Ultrafilter ι) [FreeUl U]
    (D : Sheet) [D.Tensor] [D.Rectangle] [D.Length] [D.ProductLength] [D.Ab] [D.Complete]
    (F : (UP U (fun _ => C)).Map D) [F.Total] [F.PP] [F.LengthPreserving] [F.Sym] [F.IsEquiv]
    (char : ℚ →+* (1 : C.Ob).End)
    (epiLift : EpiLift C)
    (X : F.UPLink)
    {I : Type} [Fintype I] [Nonempty I] [MeasurableSpace I] [MeasurableSingletonClass I]
    (P : Label (X.tgt * X.tgt).End I) :
    ∃ (S : F.UPLink), (∀ i, (S.src i).rk = 1) ∧
    ∃ Q : ∀ i, Label ((X * S * (X * S)).src i).End I,
      ∀ A, (X * S * (X * S)).Arr (X * S * (X * S)) (fun i => (Q i).proj A)
        (((Slot.amp X.tgt S.tgt).lab P).proj A)

end OAI.NumberTheory.BSD.RADCOM.Split
