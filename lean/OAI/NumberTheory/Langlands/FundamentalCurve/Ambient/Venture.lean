module

public import OAI.NumberTheory.Langlands.FundamentalCurve.Ambient.Market
public import OAI.NumberTheory.Langlands.FundamentalCurve.Ambient.Collect
public import OAI.NumberTheory.Langlands.FundamentalCurve.Sites.Alignment

/-!
Comparing action quotient stacks over their ambient category via a chosen
common presentation Lens. Stack equivalence input in site form:
span of quotient presentations with compatible ambient realization.
This encodes equivalences over common site (even allows commuting with
projection to common base only up to natural iso).
For every chosen alignment of covering decks, realize it by an iso
of legs uniquely and equivariantly.
-/

@[expose] public noncomputable section

namespace OAI.NumberTheory.Langlands.FundamentalCurve.Ambient

open CategoryTheory
open Sites

variable {k : Type} [Field k]
variable {C : Type 2} [Category.{1} C] {D : Display k}
variable {G H : Type} [Group G] [Group H] {A B : C}

variable (r : D.Test ⥤ C) (a : G →* End A)

/-- Realized samples of one market. -/
abbrev samples := (ride r a).proj.functor ⋙ r

variable (b : H →* End B)

/-- Stack equivalence over ambient category, via presentation uniting tests. -/
structure Venture where
  E : Display k
  [site : IsSite E]
  L : View (.refl k) E (market r a).quot
  R : View (.refl k) E (market r b).quot
  [left : IsDenseView L]
  [right : IsDenseView R]
  pair (X) : (samples r a).obj (L.obj X) ≅ (samples r b).obj (R.obj X)
  natural {X Y} (f : X ⟶ Y) :
    (samples r a).map (L.map f) ≫ (pair Y).hom =
      (pair X).hom ≫ (samples r b).map (R.map f)

namespace Venture

attribute [instance] site left right

abbrev bead (X) : (samples r a).obj X ⟶ A := (ride r a).label X 0
abbrev sample (X) (g : G) : (samples r a).obj X ⟶ A :=
  bead r a X ≫ a g⁻¹

lemma natural_bead {X Z} (f : X ⟶ Z) :
    (samples r a).map f ≫ bead r a Z = bead r a X ≫ a ((market r a).tag f) :=
  congrFun ((ride r a).matches_tag f).symm 0

lemma turn (X) (g h : G) :
    sample r a X g ≫ a h = sample r a X (g * h⁻¹) := by
  rw [sample,sample,Category.assoc,mul_inv_rev,inv_inv,map_mul]; rfl

section
variable (R : Lens D C)

lemma collect : Collect ((market R.toFunctor a).incl.functor ⋙ samples R.toFunctor a)
    (fun X => bead R.toFunctor a ((market R.toFunctor a).incl.obj X)) where
  natural f := by
    erw [natural_bead]
    erw [Deck.tag_incl,map_one,End.one_def,Category.comp_id]
    rfl
  ext h := R.ext (fun {X} v => h ((cargo R.toFunctor A 1).test X (fun _ => v)))
  desc {W} s hs := by
    let r := R.toFunctor
    let P := cargo r A 1
    let i := (market r a).incl
    obtain ⟨g,hg⟩ := R.desc (A := A) (B := W) (fun {X} v => s (P.test X (fun _ => v)))
      (fun {X Y} f v => (@hs (P.test Y (fun _ => r.map f ≫ v)) (P.test X (fun _ => v)) (P.arr f rfl)).symm)
    refine ⟨g,fun X => ?_⟩
    let x := bead r a (i.obj X)
    let Y := P.test _ (fun _ => x)
    let f : X ⟶ Y := P.arr (𝟙 _) (funext (fun i => by
      obtain rfl : i = 0 := Subsingleton.elim ..
      change x = r.map (𝟙 _) ≫ x
      simp))
    have h : r.map (𝟙 (P.proj.obj X)) ≫ s Y = s X := hs f
    change x ≫ g = s X
    erw [hg x, ← h]
    erw [r.map_id,Category.id_comp]

variable [IsSite D]
variable {E : Display k} [IsSite E] {F : View (.refl k) E (market R.toFunctor a).quot}
variable [IsDenseView F] {P : Presentation E}

lemma collectCover (m : Legend P F) :
    Collect (P.proj.functor ⋙ F.functor ⋙ samples R.toFunctor a)
      (fun X => sample R.toFunctor a (F.obj (P.proj.obj X)) (m.index X)) := by
  let Q := market R.toFunctor a
  refine ((collect a R).along ?_ m.route).transport
    (b := P.proj.functor ⋙ F.functor ⋙ samples R.toFunctor a)
    (fun X => (samples R.toFunctor a).mapIso (m.adjIso X)) ?_ _ ?_
  · intro W
    exact Q.incl.isSheaf ((ride R.toFunctor a).proj.isSheaf (R.sheaf W))
  · intro X Z f
    simpa only [Functor.map_comp] using! congrArg (samples R.toFunctor a).map (m.comm f)
  · intro X
    change (samples R.toFunctor a).map (m.adj X) ≫ bead R.toFunctor a _ ≫ a (m.index X)⁻¹ = _
    rw [← Category.assoc,natural_bead,m.adj_tag,Category.assoc]
    change bead R.toFunctor a _ ≫ (a (m.index X)⁻¹ * a (m.index X)) = _
    rw [← map_mul,inv_mul_cancel,map_one,End.one_def,Category.comp_id]

end

variable {r a b}

/-- Realizes a chosen alignment over comparison V. -/
def Carries (V : Venture r a b) (U : Deck.Alignment V.L V.R) (v : A ≅ B) : Prop :=
  ∀ X g h, (∀ x, U.dial X x * U.motion g = h) →
    sample r a (V.L.obj X) g ≫ v.hom =
      (V.pair X).hom ≫ sample r b (V.R.obj X) h

variable [IsSite D]
variable (N : Lens D C) (V : Venture N.toFunctor a b) (U : Deck.Alignment V.L V.R)

lemma carry_ext {W : C} {f g : A ⟶ W}
    (h : ∀ X m n, (∀ x, U.dial X x * U.motion m = n) →
      sample _ a (V.L.obj X) m ≫ f = sample _ a (V.L.obj X) m ≫ g) : f = g :=
  (collectCover a N U.source).ext (fun X => h _ _ _ (U.slates.label X).agree)

lemma carry_unique {v w} (hv : Carries V U v) (hw : Carries V U w) : v = w :=
  Iso.ext (carry_ext N V U (fun X m n h => (hv X m n h).trans (hw X m n h).symm))

lemma carry_eqv {v} (hv : Carries V U v) (g : G) :
    a g ≫ v.hom = v.hom ≫ b (U.motion g) := by
  apply carry_ext N V U
  intro X m n h
  rw [← Category.assoc,turn,
      ← Category.assoc _ v.hom (b _),hv X m n h,Category.assoc (V.pair X).hom,turn]
  exact hv X _ _ (fun x => by rw [map_mul,map_inv, ← mul_assoc,h])

lemma carry : ∃! v, Carries V U v := by
  obtain ⟨v,hv⟩ := (collectCover a N U.source).iso (collectCover b N U.target)
    (fun X => V.pair (U.slates.proj.obj X))
    (fun f => V.natural (U.slates.proj.map f))
  have h : Carries V U v := fun X m n k => hv (U.slates.test X ⟨m,n,k⟩)
  exact ⟨v,h,fun _ hw => carry_unique N V U hw h⟩

end Venture
end OAI.NumberTheory.Langlands.FundamentalCurve.Ambient
