module

public import OAI.NumberTheory.Langlands.AG.Rose
public import OAI.NumberTheory.Langlands.AG.Grass.Pullback

/-! # Base change for roses -/

@[expose] public section

noncomputable section

open CategoryTheory

namespace OAI.NumberTheory.Langlands.AG
open QC

variable {k : Type} [CommRing k] {X Y Z : Space k}

namespace Rose

open Langlands
open QIdeal Blowup
variable {M : QC X} (c : M ⟶ unit X)

def base (f : Y ⟶ X) :
    Rose ((pull f).map c) ⟶ Rose c :=
  (locus c).lift (ι ((pull f).map c) ≫ Grass.pullback f M 1) fun x => x.2

@[reassoc (attr := simp)] lemma base_π (f : Y ⟶ X) :
    base c f ≫ π c = π _ ≫ f := rfl

lemma base_isPullback (f : Y ⟶ X) :
    IsPullback (base c f) (π _) (π c) f := by
  refine Space.isPullback_of_app rfl ?_ ?_
  · intro A x y h h'
    exact Subtype.ext <| (Grass.isPullback f M 1).app_ext (congrArg Subtype.val h) h'
  · rintro A ⟨⟨x,pt⟩,hx⟩ y e
    change x = f.app y at e
    subst x
    exact ⟨⟨⟨y,pt⟩,hx⟩,rfl,rfl⟩

lemma stamp_base (f : Y ⟶ X) :
    (stamp c).pull (base c f) = stamp ((pull f).map c) := rfl

private def one (X : Space k) : Stamp X where
  L := ⟨unit X, fun _ _ => HasRank.self _⟩
  e := 𝟙 _

private lemma one_reg (X : Space k) : (one X).Regular where
  mono := inferInstanceAs (Mono (𝟙 _))
  factor f _ := ⟨f,rfl⟩
  detect g h :=
    imageIdeal_eq_top.mp (show imageIdeal (g : _ ⟶ unit X) = ⊤ from
      h.trans (imageIdeal_eq_top.mpr (Surjective.of_isIso (𝟙 _))))

lemma isIso_of_top (h : imageIdeal c = ⊤) : IsIso (π c) := by
  let r : Route c (𝟙 _) := ⟨one X,c,imageIdeal_eq_top.mp h,rfl⟩
  exact ⟨lift r, (eq_lift (r.pull (π c)) (𝟙 _) rfl (one_reg _)).symm, rfl⟩

end Rose
end OAI.NumberTheory.Langlands.AG
