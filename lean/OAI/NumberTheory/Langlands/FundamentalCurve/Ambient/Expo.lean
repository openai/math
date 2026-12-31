module

public import OAI.NumberTheory.Langlands.FundamentalCurve.Ambient.Link
public import OAI.NumberTheory.Langlands.FundamentalCurve.Ambient.Venture

/-!
Realizing comparison of action quotient stacks over ambient category.
-/

@[expose] public noncomputable section

namespace OAI.NumberTheory.Langlands.FundamentalCurve.Ambient

open CategoryTheory
open Sites

namespace Dock

variable {l : Type} [Field l]
variable {C : Type 2} [Category.{1} C]
variable {F : Aff l ⥤ C} (N : Dock F)

lemma sheaf (W : C) : Presheaf.IsSheaf N.site.J (take N.realize W) := by
  let P := take N.realize W
  have : IsIso (toSheafify N.site.J P) := by
    rw [NatTrans.isIso_iff_isIso_app]
    suffices ∀ X, IsIso ((toSheafify N.site.J P).app (Opposite.op X)) from
      fun X => this X.unop
    refine N.cases (fun i X => ?_)
    let b := N.b i
    let v := (N.add i).functor
    have : IsIso (toSheafify b.D.J (v.op ⋙ P)) := isIso_toSheafify _ (b.S.sheaf W)
    have : IsIso (Functor.whiskerLeft v.op (toSheafify N.site.J P)) := by
      rw [← v.toSheafify_pullbackSheafificationCompatibility _ b.D.J]
      let j := (sheafToPresheaf b.D.J _).mapIso
        ((v.pushforwardContinuousSheafificationCompatibility (Type 1) b.D.J N.site.J).app P)
      change IsIso (toSheafify b.D.J (v.op ⋙ P) ≫ j.hom)
      infer_instance
    exact (NatTrans.isIso_iff_isIso_app _).mp this (Opposite.op X)
  exact (Presheaf.isSheaf_of_iso_iff (asIso (toSheafify N.site.J P))).2
    ((presheafToSheaf N.site.J _).obj P).property

abbrev lens (i : N.I) : Lens N.site C where
  toFunctor := N.realize
  sheaf := N.sheaf
  equiv := by
    have := (N.add i).restrictSheaf_isEquivalence (Type 1)
    have : (see N.realize N.sheaf ⋙ (N.add i).restrictSheaf (Type 1)).IsEquivalence :=
      (N.b i).S.equiv
    exact Functor.isEquivalence_of_comp_right _ ((N.add i).restrictSheaf (Type 1))
  full _ := Locally.all (fun _ _ => ⟨_,rfl⟩)

  faithful h := by cases h; exact Locally.all (fun _ _ => rfl)

end Dock

variable {k l : Type} [Field k] [Field l]
variable {C : Type 2} [Category.{1} C]
variable {G H : Ground} {F : Frame k G.Z} {F' : Frame l H.Z}
variable {p : F.site.Sh ⥤ C} {q : F'.site.Sh ⥤ C}

namespace Link

variable [IsSite F.site] [IsSite F'.site]
variable (w : Link p q)

abbrev here : Lane w.e w.s true w.dock.realize (leg p true) where
  i := Duet.L w.σ
  test _ := Iso.refl _
  natural _ := (Category.comp_id _).trans (Category.id_comp _).symm
  way := Iso.refl _

abbrev Bridge := Venture w.dock.realize (action p true) (action q true)

variable (V : w.Bridge)

theorem overAlign (h : SimpleSite (F.pow 1)) (h' : SimpleSite (F'.pow 1)) :
    Nonempty (Deck.Alignment V.L V.R) :=
  Deck.hasAlignment _ _ (Deck.universal _ (w.here.simple h))
    (Deck.universal _ ((w.right true).simple h'))

theorem overRealize [p.IsEquivalence] [q.IsEquivalence] [AllMoves F] [AllMoves F']
    (U : Deck.Alignment V.L V.R) :
    ∃! v : leg p true ≅ leg q true, V.Carries U v ∧ motion v = U.motion := by
  let N := w.dock.lens false
  obtain ⟨v,h,k⟩ := Venture.carry N V U
  exact ⟨v, ⟨h, (carries_iff v _).mp (Venture.carry_eqv N V U h)⟩, fun _ hv => k _ hv.1⟩

end Link
end OAI.NumberTheory.Langlands.FundamentalCurve.Ambient
