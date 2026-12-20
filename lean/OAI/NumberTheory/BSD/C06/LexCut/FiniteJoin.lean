module

public import OAI.NumberTheory.BSD.C06.LexCut.Width
public import OAI.NumberTheory.BSD.C06.Lex.DiagAffine

/-!
# Criteria for finite joins

For BSD. In particular at widths where constituents are good and
where the pointwise join has affine-diagonal length, the categorical
join is pointwise and good.
-/

@[expose] public section

namespace OAI.NumberTheory.BSD

open RankCircuits.EC (Geo)
open ShaFiniteness Stage Obj HeckeWeil.AR
open scoped ComplexOrder

class LexJoin : Prop where
  exists_iSup_kernel {E : Geo} {J : Scope} {C : Stage} [C.Full]
      {F : LexMod (widthChart E J) C} {ι : Type} [Fintype ι] (X : ι → F.Cut) :
      ∃ (G : LexMod (widthChart E J) C) (K : G.Cut), ∀ w,
        (G.eval w).vol = ∑ i, len ((X i).eval w) ∧
        len (⨆ i, (X i).eval w) = (G.eval w).vol - len (K.eval w)
  iSup_diagAffine_lift {E : Geo} {J : Scope} {C : Stage} [C.Full]
      {F : LexMod (widthChart E J) C} {ι : Type} [Finite ι] (X : ι → F.Cut) {x y : Width} :
      GoodWidthIn J x → (∀ i, (X i).Good x) →
      DiagAffine J x (fun w => len (⨆ i, (X i).eval w)) →
      GoodWidthIn J y → (DiagonalWidthIn J (y - x) ∨ (y - x).PD J) →
      (⨆ i, X i).Good y ∧ (⨆ i, X i).eval y = ⨆ i, (X i).eval y

theorem LexJoin.iSup_diagAffine [LexJoin]
    {E : Geo} {J : Scope} {C : Stage} [C.Full]
    {F : LexMod (widthChart E J) C} {ι : Type} [Finite ι] (X : ι → F.Cut) {x : Width}
    (hx : GoodWidthIn J x) (h : ∀ i, (X i).Good x)
    (ha : DiagAffine J x (fun w => len (⨆ i, (X i).eval w))) :
    (⨆ i, X i).Good x ∧ (⨆ i, X i).eval x = ⨆ i, (X i).eval x :=
  LexJoin.iSup_diagAffine_lift X hx h ha hx (.inl (sub_self x ▸ DiagonalWidthIn.zero))

end OAI.NumberTheory.BSD
