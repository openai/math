module
public import OAI.NumberTheory.BSD.RADCOM.C08.Split.LabelDefs
public import OAI.NumberTheory.BSD.RADCOM.C06.Split.Defs
public import OAI.NumberTheory.BSD.RADCOM.Cat.UP.LinkOps
public import OAI.NumberTheory.BSD.RADCOM.Cat.Length.MapDefs
public import OAI.NumberTheory.BSD.RADCOM.Cat.FreeUl

/-!
# Splitting and amplification
-/

@[expose] public section
noncomputable section
namespace OAI.NumberTheory.BSD.RADCOM.Split
open Sheet

class AmplifyTask [UPTheory] : Prop where
  amplify
    (C : Sheet) [C.Tensor] [C.Rectangle] [C.Length] [C.ProductLength] [C.Ab] [C.Complete]
    {ι : Type*} [Small.{1} ι] (U : Ultrafilter ι) [FreeUl U]
    (D : Sheet) [D.Tensor] [D.Rectangle] [D.Length] [D.ProductLength] [D.Ab] [D.Complete]
    (F : (UP U (fun _ => C)).Map D) [F.Total] [F.PP] [F.LengthPreserving] [F.Sym] [F.IsEquiv]
    [Splitting C]
    (K : Type) [MetricSpace K] [Group K] [IsTopologicalGroup K] [CompactSpace K]
    [MeasurableSpace K] [BorelSpace K]
    (X S : D.Ob) (hX : 0 < X.rk) (hS : 0 < S.rk)
    (L : Label (X * X).End K) (hL : L.IsCocycle) :
    let J := (Slot.amp X S).lab L
    J.IsCocycle ∧ ((∃ M, J.Splits M) → ∃ M, L.Splits M)

end OAI.NumberTheory.BSD.RADCOM.Split
