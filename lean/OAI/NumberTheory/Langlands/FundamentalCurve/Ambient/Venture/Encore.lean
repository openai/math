module

public import OAI.NumberTheory.Langlands.FundamentalCurve.Ambient.Expo
public import OAI.NumberTheory.Langlands.FundamentalCurve.Sites.Slate

@[expose] public noncomputable section

namespace OAI.NumberTheory.Langlands.FundamentalCurve.Ambient
open CategoryTheory Sites


/-!
# Leg realization reproduces the stack comparison

Continue Expo, at market decks on a common dock site. On the equivariant
refinement (`slateAction`), compare quotient presentations. The map
of actions given by leg realization/postcomposition gives a quotient
comparison: on slates, source-down followed by this vs target-down.
They agree up to natural iso, of tag one with exactly prescribed
base map (so for a span over dock, this is vertical).
-/

variable {l : Type} [Field l]
  {C : Type 2} [Category.{1} C] {D : Display l}
  {G H : Type} [Group G] [Group H] {A B : C}
  {a : G →* End A} {b : H →* End B}

namespace Venture

section
variable {r : D.Test ⥤ C}

/-- Equivariant map acts on quotient presentation by postcomposition. -/
abbrev play (f : A ⟶ B) (φ : G →* H)
    (h : ∀ g, a g ≫ f = f ≫ b (φ g)) :
    DisplayMap (market r a).quot (market r b).quot :=
  (ride r a).map (ride r b) φ {
    app := fun _ x i => x i ≫ f
    resp := by
      intro X Y p x y h
      change x = fun i => r.map p ≫ y i at h
      subst x
      exact funext (fun _ => Category.assoc ..)
  } (by
    intro g X x
    refine funext (fun i => ?_)
    change (x i ≫ f) ≫ _ = (_ ≫ a g) ≫ f
    rw [Category.assoc,Category.assoc,h])

variable {E : Display l} {F : View (.refl l) E (market r a).quot}
  {P : Presentation E} (L : Legend P F)

lemma proj_adj (X : P.site.Test) :
    (ride r a).proj.map (L.adj X) = 𝟙 ((ride r a).proj.obj (F.obj (P.proj.obj X))) := by
  let i := L.adjIso X
  have : (ride r a).proj.map i.inv = 𝟙 _ := rfl
  have t := congrArg (ride r a).proj.map i.hom_inv_id
  rw [DisplayMap.map_comp,DisplayMap.map_id,this] at t
  exact (Category.comp_id _).symm.trans t

lemma proj_down (s : P.Act H) {X Y} (f : X ⟶ Y) :
    (ride r a).proj.map ((L.down s).map f) =
      (ride r a).proj.map (F.map (s.proj.map f)) := by
  have t := congrArg (ride r a).proj.map (L.down_comm s f)
  rw [DisplayMap.map_comp, DisplayMap.map_comp, proj_adj, proj_adj] at t
  exact ((Category.comp_id _).symm.trans t).trans (Category.id_comp _)

end

variable {F : Aff l ⥤ C} {N : Dock F}

section
variable {X Y : (market N.realize b).quot.Test}

/-- Arrow over ambient arrow, tag 1. -/
abbrev agree (f : ((samples N.realize b).obj X) ⟶ (samples N.realize b).obj Y)
    (h : bead _ _ X = f ≫ bead _ _ Y) : X ⟶ Y :=
  (ride N.realize b).arr 1 f (by
    rw [Presentation.Act.one]
    refine funext (fun i => ?_)
    obtain rfl : i = 0 := Subsingleton.elim ..
    exact h)

abbrev agreeIso (e : ((samples N.realize b).obj X) ≅ (samples N.realize b).obj Y)
    (h : bead _ _ X = e.hom ≫ bead _ _ Y) : X ≅ Y where
  hom := agree _ h
  inv := agree e.inv (by rw [h,e.inv_hom_id_assoc])
  hom_inv_id := (ride _ _).hom_ext (one_mul _) e.hom_inv_id
  inv_hom_id := (ride _ _).hom_ext (one_mul _) e.inv_hom_id
end

/-- Realization agrees with the input stack comparison on its arc.
Use with `Link.overRealize` and `Venture.carry_eqv`. -/
theorem encore (V : Venture N.realize a b) (U : Deck.Alignment V.L V.R) (v : A ≅ B)
    (hv : V.Carries U v) (h : ∀ g, a g ≫ v.hom = v.hom ≫ b (U.motion g)) :
    ∃ e : (U.source.down U.slateAction).functor ⋙ (play v.hom U.motion.toMonoidHom h).functor ≅
      (U.target.down U.slateAction).functor,
      ∀ X, (samples N.realize b).map (e.hom.app X) = (V.pair (U.slateAction.proj.obj X)).hom ∧
        (market N.realize b).tag (e.hom.app X) = 1 := by
  let i := U.source.down U.slateAction
  let j := U.target.down U.slateAction
  let p := play (r:=N.realize) v.hom U.motion.toMonoidHom h
  let app (X) : p.obj (i.obj X) ≅ j.obj X :=
    agreeIso (V.pair (U.slateAction.proj.obj X)) <|
      hv _ _ _ (U.slateAction.label X).agree
  refine ⟨NatIso.ofComponents app ?_, fun _ => ⟨rfl,rfl⟩⟩
  intro X Y f
  change p.map (i.map f) ≫ (app Y).hom = (app X).hom ≫ j.map f
  refine (ride _ _).hom_ext ?_ ?_
  · change 1 * U.motion ((market N.realize a).tag (i.map f)) = (market _ b).tag (j.map f) * 1
    rw [one_mul,mul_one,U.source_equivariant,U.target_equivariant]
  · rw [DisplayMap.map_comp, DisplayMap.map_comp]
    change (ride _ a).proj.map (i.map f) ≫ _ = _ ≫ (ride _ b).proj.map (j.map f)
    rw [proj_down,proj_down]
    exact V.natural (U.slateAction.proj.map f)

/-- Alignment ambiguity acts also on the realization. -/
theorem carry_ambiguity [IsSite D] (M : Lens D C)
    (V : Venture M.toFunctor a b) (h : (market M.toFunctor a).UniversalDiscrete)
    (U U' : Deck.Alignment V.L V.R) {v v' : A ≅ B}
    (hv : V.Carries U v) (hv' : V.Carries U' v') :
    ∃! c : H, (∀ g, U'.motion g = c⁻¹ * U.motion g * c) ∧
      (∀ X x, U'.dial X x = U.dial X x * c) ∧
      v.hom ≫ b c⁻¹ = v'.hom := by
  obtain ⟨c,⟨hm,hd⟩,uniq⟩ := Deck.alignment_unique h U U'
  refine ⟨c,⟨hm,hd,?_⟩,fun _ h => uniq _ ⟨h.1,h.2.1⟩⟩
  apply carry_ext M V U
  intro X g i hi
  rw [← Category.assoc,hv X g i hi,Category.assoc,turn,inv_inv]
  refine (hv' X _ _ (fun x => ?_)).symm
  rw [hm,hd,mul_assoc,mul_assoc,mul_inv_cancel_left,← mul_assoc,hi]

end Venture
end OAI.NumberTheory.Langlands.FundamentalCurve.Ambient
