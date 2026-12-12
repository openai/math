import OAI.CategoryTheory.DG.CellGenerators

/-!
Preservation of generating pushouts gives criteria for preserving cofibrations and their pushouts.
-/

/-! ## Testing preservation of cellular pushouts (and cofibrations) -/

namespace OAI.CategoryTheory.DG

noncomputable section

section

open _root_.CategoryTheory _root_.CategoryTheory.Limits
open MorphismProperty

set_option backward.isDefEq.respectTransparency false

namespace CellGenerators

variable {C : Type 1} [Category.{0} C] {D : Type 1} [Category.{0} D]
    (F : C ⥤ D) {X Y Z : C}

/-- F carries pushouts along the given map to pushouts. -/
def cobases : MorphismProperty C :=
  fun X _ f => ∀ {Z : C} (u : X ⟶ Z), PreservesColimit (span f u) F

namespace Cobase

variable [HasColimits C] [HasColimits D]

section
variable [PreservesColimitsOfShape (Discrete WalkingPair) F]

lemma binary (X Y : C) :
    IsPushout (initial.to _) (initial.to _)
      (F.map (coprod.inl : X ⟶ X ⨿ Y)) (F.map coprod.inr) :=
  IsPushout.of_is_coproduct
    (isColimitOfHasBinaryCoproductOfPreservesColimit F X Y)
    initialIsInitial

lemma slide (u : X ⟶ Y) (Z : C) :
    IsPushout (F.map (coprod.inl : X ⟶ X ⨿ Z)) (F.map u)
      (F.map (coprod.map u (𝟙 Z))) (F.map coprod.inl) := by
  refine IsPushout.of_top ?_ ?_ (binary F X Z).flip
  · rw [initial.to_comp, ← F.map_comp, coprod.inr_map, Category.id_comp]
    exact (binary F Y Z).flip
  · rw [← F.map_comp, ← F.map_comp, coprod.inl_map]

lemma coprod_inl (X Y : C) : cobases F (coprod.inl : X ⟶ X ⨿ Y) := by
  intro Z u
  exact (slide (𝟭 C) u Y).preservesColimit_span_iff.mpr (slide F u Y)

end

omit [HasColimits C] [HasColimits D] in
lemma identity (X : C) : cobases F (𝟙 X) := by
  intro Z u
  rw [IsPushout.of_id_fst.preservesColimit_span_iff, F.map_id, F.map_id]
  exact IsPushout.of_id_fst

omit [HasColimits D] in
lemma comp (f : X ⟶ Y) (g : Y ⟶ Z) (hf : cobases F f) (hg : cobases F g) :
    cobases F (f ≫ g) := by
  intro W u
  let l := IsPushout.of_hasPushout f u
  let r := IsPushout.of_hasPushout g (pushout.inl f u)
  have := hf u
  have := hg (pushout.inl f u)
  rw [(l.paste_horiz r).preservesColimit_span_iff, F.map_comp, F.map_comp]
  exact (l.map F).paste_horiz (r.map F)

def comparison (u : X ⟶ Y) :
    Under.post F ⋙ Under.pushout (F.map u) ⋙ Under.forget (F.obj Y) ⟶
    Under.pushout u ⋙ Under.forget Y ⋙ F where
  app f := pushoutComparison F f.hom u
  naturality := by
    intro f g p
    apply pushout.hom_ext
    · erw [pushout.inl_desc_assoc, inl_comp_pushoutComparison_assoc,
        Category.assoc, inl_comp_pushoutComparison,
        ← F.map_comp, ← F.map_comp, pushout.inl_desc]
    · erw [pushout.inr_desc_assoc, inr_comp_pushoutComparison_assoc, inr_comp_pushoutComparison,
        ← F.map_comp, pushout.inr_desc]

lemma comparison_iff (f : X ⟶ Y) (u : X ⟶ Z) :
    PreservesColimit (span f u) F ↔
      isomorphisms D ((comparison F u).app (Under.mk f)) := by
  change _ ↔ IsIso (pushoutComparison F f u)
  exact ⟨fun _ => inferInstance, fun _ => PreservesPushout.of_iso_comparison F⟩

lemma closedUnderRetract : ClosedUnderRetract (cobases F) := by
  intro X Y Z f g s r e h hg W u
  exact (comparison_iff F f u).mpr (test_closedUnderRetract _ _ f g s r e h
    ((comparison_iff F g u).mp (hg u)))

lemma seq [PreservesColimitsOfShape ℕ F] : ClosedUnderSeqComp (cobases F) := by
  intro A c hc h
  have all (n) : cobases F (A.map (homOfLE (Nat.zero_le n))) := by
    induction n with
    | zero =>
      rw [show homOfLE (Nat.zero_le 0) = 𝟙 0 from rfl, A.map_id]
      exact identity F _
    | succ n ih =>
      rw [show homOfLE (Nat.zero_le n.succ) =
        homOfLE (Nat.zero_le n) ≫ homOfLE (Nat.le_succ n) from rfl, A.map_comp]
      exact comp F _ _ ih (h n)
  intro W u
  have : PreservesColimitsOfShape ℕ (Under.post (X := A.obj 0) F) := by
    have : PreservesColimitsOfShape ℕ
        (Under.post (X := A.obj 0) F ⋙ Under.forget _) :=
      inferInstanceAs (PreservesColimitsOfShape ℕ (Under.forget (A.obj 0) ⋙ F))
    exact preservesColimitsOfShape_of_reflects_of_preserves _ (Under.forget _)
  exact (comparison_iff ..).mpr (test_underCocone _ A (comparison F u)
    (fun n => (comparison_iff ..).mp (all n u)) hc)

end Cobase

section
variable [HasCofFactorization D] [HasInitial D]

lemma free_coproduct {I : Type} (A : Discrete I ⥤ D) (h : ∀ i, Cofibrant (A.obj i))
    {c : Cocone A} (hc : IsColimit c) : Cofibrant c.pt := by
  intro X Y p hp
  constructor
  intro u v _
  have lifts (i) : HasLiftingProperty (initial.to (A.obj i)) p := h i p hp
  let sq (i) : CommSq u (initial.to (A.obj i)) p (c.ι.app i ≫ v) :=
    ⟨initial.hom_ext ..⟩
  let t : Cocone A := ⟨X, ⟨fun i => (sq i).lift, by
    intro i j f
    have : i = j := congrArg Discrete.mk (Discrete.eq_of_hom f)
    subst j
    erw [A.map_id, Category.id_comp, Category.comp_id]⟩⟩
  refine ⟨⟨⟨hc.desc t, initial.hom_ext .., hc.hom_ext (fun i => ?_)⟩⟩⟩
  rw [hc.fac_assoc]
  exact (sq i).fac_right

end

variable [HasColimits C] [HasColimits D] {K : CellGenerators C}
  (P : K.SmallObjectArgument) [PreservesColimitsOfShape ℕ F]

lemma SmallObjectArgument.cobases [PreservesColimitsOfShape (Discrete WalkingPair) F]
    (cells : ∀ {X : C} {I : Type} (b : I → K.boundaries.obj X), CellGenerators.cobases F
        (P.attach b).ι) :
    K.liftingClass.llp ≤ CellGenerators.cobases F :=
  P.induction _ ⟨cells, fun _ _ => Cobase.coprod_inl F _ _, Cobase.comp F, Cobase.seq F⟩
    (Cobase.closedUnderRetract F)

lemma SmallObjectArgument.preservesCof [HasCofFactorization D]
    (coproducts : ∀ I : Type, PreservesColimitsOfShape (Discrete I) F)
    (point : Cofibrant (F.obj K.point))
    (cells : ∀ {X : C} {I : Type} (b : I → K.boundaries.obj X), cof D (F.map (P.attach b).ι)) :
    K.liftingClass.llp ≤ (cof D).inverseImage F := by
  refine P.induction _ ⟨cells, ?_, ?_, ?_⟩ (closedUnderRetract_of_retract _)
  · intro X I
    change cof D (F.map _)
    exact of_isPushout (Cobase.binary F X _) (free_coproduct _ (fun _ => point)
      (isColimitOfPreserves F (colimit.isColimit (Discrete.functor (fun _ : I => K.point)))))
  · intro _ _ _ f g hf hg
    change cof D (F.map _)
    rw [F.map_comp]
    exact comp_mem _ _ _ hf hg
  · intro _ _ hc h
    exact closedUnderSeqComp (cof D) (isColimitOfPreserves F hc) h

end CellGenerators
end

namespace CellGenerators

open _root_.CategoryTheory _root_.CategoryTheory.Limits MorphismProperty Functor

set_option backward.isDefEq.respectTransparency false

/-! ## Transfer along a reflective adjunction -/

universe u v u' v'

variable {C : Type u} [Category.{v} C] {D : Type u'} [Category.{v'} D]
    [HasCofFactorization C] {L : C ⥤ D} {R : D ⥤ C}
    (adj : L ⊣ R)

include adj in
lemma cof_adj (T : MorphismProperty D)
    (right : T ≤ (trivialFib C).inverseImage R) :
    cof C ≤ T.llp.inverseImage L := by
  intro _ _ i hi _ _ p hp
  exact (adj.hasLiftingProperty_iff i p).mpr (hi _ (right _ hp))

variable [IsIso adj.counit]
include adj

lemma reflective_factor (T : MorphismProperty D) [T.IsStableUnderRetracts]
    (right : T ≤ (trivialFib C).inverseImage R)
    (left : trivialFib C ≤ T.inverseImage L) :
    HasFunctorialFactorization T.llp T := by
  let H := functorialFactorizationData (cof C) (trivialFib C)
  refine ⟨⟨{
    Z := R.mapArrow ⋙ H.Z ⋙ L
    i := whiskerLeft Arrow.leftFunc (inv adj.counit) ≫
      whiskerLeft R.mapArrow (whiskerRight H.i L)
    p := whiskerLeft R.mapArrow (whiskerRight H.p L) ≫
      whiskerLeft Arrow.rightFunc adj.counit
    fac := ?_
    hi := fun _ => (T.llp.cancel_left_of_respectsIso _ _).mpr (cof_adj adj T right _ (H.hi _))
    hp := fun _ => (T.cancel_right_of_respectsIso _ _).mpr (left _ (H.hp _))
  }⟩⟩
  refine NatTrans.ext (funext fun f => ?_)
  let g := R.mapArrow.obj f
  change ((inv adj.counit).app f.left ≫ L.map (H.i.app g)) ≫
    L.map (H.p.app g) ≫ adj.counit.app f.right = f.hom
  rw [Category.assoc, ← Category.assoc (L.map _), ← L.map_comp, H.fac_app]
  erw [adj.counit.naturality f.hom]
  simp

omit adj [IsIso adj.counit] in
lemma pushoutInclusion_weakEq [Relative D] [HasPushouts D]
    {X Y Z W : D} {i : X ⟶ Y} {f : X ⟶ Z} {g : Y ⟶ W} {j : Z ⟶ W}
    (sq : IsPushout i f g j) :
    equivs D ((pushoutInclusion f).app (Under.mk i)) ↔ WeakEq g := by
  conv_rhs => rw [← sq.inl_isoPushout_inv]
  exact (WeakEq.iso _).left.symm

lemma reflective_clean [HasCofFactorization D] [Relative C] [Relative D]
    [HasPushouts C] [HasPushouts D]
    [(equivs D).IsStableUnderRetracts] [LeftProper C]
    (left : trivialFib C ≤ (trivialFib D).inverseImage L)
    (dl : Homotopical L) (dr : Homotopical R) : LeftProper D where
  cobase {X Y Z W i f g j} sq hi wf := by

    let H := factorizationData (cof C) (trivialFib C) (R.map i)
    let s := IsPushout.of_hasPushout H.i (R.map f)
    have vl := dl (LeftProper.cobase s H.hi (dr wf))

    let T := R ⋙ L
    let sq' : CommSq (L.map H.i) (T.map i) (L.map H.p) (𝟙 _) :=
      ⟨by rw [← L.map_comp, H.fac, Category.comp_id]; rfl⟩
    have ht : cof D (T.map i) := by
      apply ((cof D).cancel_right_of_respectsIso _ (adj.counit.app Y)).mp
      erw [adj.counit.naturality i]
      exact ((cof D).cancel_left_of_respectsIso _ _).mpr hi
    have : HasLiftingProperty (T.map i) (L.map H.p) :=
      ht _ (left _ H.hp)

    have := adj.isLeftAdjoint
    have : PreservesColimitsOfShape WalkingSpan T :=
      preservesColimitsOfShape_of_natIso (asIso adj.counit).symm
    have wt : WeakEq (T.map g) :=
      (pushoutInclusion_weakEq (sq.map T)).mp
        (test_closedUnderRetract _ _ _ _ _ _ sq'.fac_left sq'.fac_right
          ((pushoutInclusion_weakEq (s.map L)).mpr vl))

    apply (WeakEq.iso (adj.counit.app Y)).right.mp
    erw [← adj.counit.naturality g]
    exact wt.comp (WeakEq.iso _)

end CellGenerators

end

end OAI.CategoryTheory.DG
