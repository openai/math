module
public import OAI.NumberTheory.BSD.RADCOM.C02.SepCat
public import OAI.NumberTheory.BSD.RADCOM.Cat.Length.MapDefs
public import OAI.NumberTheory.BSD.RADCOM.Cat.UP.Defs

/-!
# Transport of categorical separation
-/

@[expose] public section

noncomputable section

namespace OAI.NumberTheory.BSD.RADCOM.Sep

open Sheet

open Filter

/-- Has a witness to this request. -/
abbrev Has (r : Request) (C : Sheet) [C.Length] : Prop :=
  ∃ (A : C.Ob) (x : r.ix → C.Cut), CatMeets r A x

class Transfer : Prop where
  map {C D : Sheet} [C.Length] [D.Length] (F : C.Map D)
    [F.Total] [F.PP] [F.LengthPreserving] {r : Request} :
    Nonempty (C.Linear ℚ) → Nonempty (D.Linear ℚ) → Has r C → Has r D

class UPTransfer : Prop where
  up [UPTheory] {ι : Type*} [Small.{1} ι] (U : Ultrafilter ι)
    (C : ι → Sheet) [∀ i, (C i).Length] {r : Request} :
    (∀ i, Nonempty ((C i).Linear ℚ)) →
    (∀ᶠ i in (U : Filter ι), Has r (C i)) →
    Nonempty ((UP U C).Linear ℚ) →
    Has r (UP U C)

end OAI.NumberTheory.BSD.RADCOM.Sep
