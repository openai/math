module
public import OAI.NumberTheory.BirchSwinnertonDyer.BSD.P4.BasinBasic
public import OAI.NumberTheory.BirchSwinnertonDyer.BSD.Physical
public import OAI.NumberTheory.BirchSwinnertonDyer.BSD.P5.Delta.Wallet
public import OAI.NumberTheory.BirchSwinnertonDyer.BSD.AQSupport

/-!
# Supported wallet

Support throughout: spread of all model axes. The forgetful functor
to `Wallet` is faithful, hence so is realization in lattices. All
objects have actual integral presentations on these axes.
-/

@[expose] public noncomputable section

namespace OAI.NumberTheory.BirchSwinnertonDyer.BSD.P5.Delta

open _root_.CategoryTheory CategoryTheory P4 Log

variable (B : Basin)

namespace SWallet

/-- Context inBlock at all model axes. -/
abbrev ring : Subring B.R.A :=
  B.R.palette.live (B.model.spread B.model.axes)

abbrev ringQ : Subring B.R.AQ :=
  B.R.paletteAQ.live (B.model.spread B.model.axes)

abbrev cash : RawOver (ring B) ⥤ RawOver (ringQ B) :=
  RawOver.baseChange B.R.W.aAQ (fun _ h => h)

end SWallet

/-- Integral objects, rational arrows, with support. -/
abbrev SWallet :=
  InducedCategory (RawOver (SWallet.ringQ B)) (SWallet.cash B).obj

namespace SWallet

/-- Underlying supported integral object. -/
abbrev back {B : Basin} (X : SWallet B) : RawOver (ring B) := X

/-- Underlying supported rational data. -/
abbrev bill : SWallet B ⥤ RawOver (ringQ B) :=
  inducedFunctor _

/-- Forget support. -/
abbrev free : SWallet B ⥤ Wallet B.R.W where
  obj X := X.back.raw
  map f := ⟨f.hom.raw⟩
  map_id _ := rfl
  map_comp _ _ := rfl

instance : (free B).Additive where
  map_add := rfl

lemma bill_free :
    free B ⋙ Wallet.bill B.R.W = bill B ⋙ RawOver.forget _ := rfl

instance : (free B).Faithful where
  map_injective h :=
    InducedCategory.hom_ext (Proj.Hom.raw_ext (congrArg (Wallet.bill _).map h))

/-- Add the rational denominators. -/
abbrev add : RawOver (ring B) ⥤ SWallet B where
  obj X := X
  map f := ⟨(cash B).map f⟩
  map_id X := InducedCategory.hom_ext ((cash B).map_id X)
  map_comp f g := InducedCategory.hom_ext ((cash B).map_comp f g)

instance : (add B).Additive where
  map_add := InducedCategory.hom_ext (cash B).map_add

lemma free_add :
    add B ⋙ free B = RawOver.forget _ ⋙ Wallet.add _ := rfl

/-- Stamp an object with support. -/
abbrev make (X : Raw B.R.A) (h : X.over (ring B)) : SWallet B :=
  RawOver.lift X h

theorem free_make (X : Raw B.R.A) (h : X.over (ring B)) :
    (free B).obj (make B X h) = (Wallet.add _).obj X := rfl

variable {B} {X Y : SWallet B}

/-- Stamp a Wallet morphism with support. -/
abbrev hom (f : (free B).obj X ⟶ (free B).obj Y)
    (h : f.hom.over (ringQ B)) : X ⟶ Y :=
  ⟨RawOver.liftHom f.hom h⟩

theorem free_hom (f : (free B).obj X ⟶ (free B).obj Y)
    (h : f.hom.over (ringQ B)) :
    (free B).map (hom (X := X) (Y := Y) f h) = f := rfl

end SWallet

end OAI.NumberTheory.BirchSwinnertonDyer.BSD.P5.Delta
