import OAI.CategoryTheory.DG.SplitCofibrations

/-!
Attaching cells along subset probes reduces on the active category to pointwise attachment at all
active images.
-/

namespace OAI.CategoryTheory.DG

noncomputable section

open _root_.CategoryTheory Category Limits Functor MonoidalCategory

set_option backward.isDefEq.respectTransparency false

universe v w u s

namespace JointPushout

variable {C : Type u} [Category.{v} C]
  {I : Type} {W Y : I → C} {X Z : C}
  {t : ∀ i, W i ⟶ X} {f : ∀ i, W i ⟶ Y i}
  {a : X ⟶ Z} {b : ∀ i, Y i ⟶ Z}

lemma under_push (h : JointPushout (fun _ => 𝟭 C) t f a b)
    {W' Y' : I → C} {f' : ∀ i, W' i ⟶ Y' i}
    (u : ∀ i, W' i ⟶ W i) (v : ∀ i, Y' i ⟶ Y i)
    (hp : ∀ i, IsPushout (f' i) (u i) (v i) (f i)) :
    JointPushout (fun _ => 𝟭 C)
      (fun i => u i ≫ t i) f' a (fun i => v i ≫ b i) where
  w i := by rw [assoc, h.w, (hp i).w_assoc]

  exists_desc c d hcd := by
    choose e hv hf using fun i => (hp i).exists_desc (d i) (t i ≫ c) (by
      erw [← assoc, hcd])
    obtain ⟨g, e₁, e₂⟩ := h.exists_desc c e (fun i => (hf i).symm)
    exact ⟨g, e₁, fun i => by rw [assoc, e₂, hv]⟩
  ext h₁ h₂ := h.ext h₁ (fun i => (hp i).hom_ext (by
    rw [← assoc, ← assoc, h₂]) (by
    erw [← assoc, ← assoc (f i), ← h.w]
    dsimp
    rw [assoc, assoc, h₁]))

variable {D : Type s} [Category.{w} D]
  [HasColimitsOfSize.{0, 0} C] [HasColimitsOfSize.{0, 0} D]

lemma map_id_jointPushout (h : JointPushout (fun _ => 𝟭 C) t f a b)
    (F : C ⥤ D) [PreservesColimitsOfShape (WidePushoutShape I) F]
    [PreservesColimitsOfShape WalkingSpan F] :
    JointPushout (fun _ => 𝟭 D) (fun i => F.map (t i)) (fun i => F.map (f i))
      (F.map a) (fun i => F.map (b i)) := by
  apply id_iff.mpr
  have H := (SplitExtension.Coproduct.square F f).paste_vert ((id_iff.mp h).map F)

  have e {P : I → C} {Q : C} (g : ∀ i, P i ⟶ Q) :
      sigmaComparison F P ≫ F.map (Sigma.desc g) =
      Sigma.desc (fun i => F.map (g i)) := by
    apply Sigma.hom_ext
    intro i
    rw [ι_comp_sigmaComparison_assoc, ← F.map_comp, Sigma.ι_comp_desc, Sigma.ι_comp_desc]
  rwa [e, e] at H

end JointPushout

namespace PreservesSlots

variable {K : Type} [SmallCategory K] [HasProjections K]
  {C : Type u} [Category.{v} C] [MonoidalCategory C] [SymmetricCategory C]
  [HasColimitsOfSize.{0, 0} C]

lemma normalizeLan_desc {J : Type} [SmallCategory J] [HasProjections J]
    {F : J ⥤ K} (h : PreservesSlots F) {X : SplitDiagram J C} {Y : SplitDiagram K C}
    (g : X ⟶ (h.pull C).obj Y) :
    (h.normalizeLan C).app X ≫
      (SplitDiagram.forget K C).map (((h.splitExtensionAdj C).homEquiv X Y).symm g) =
    ((h.activeCat.lanAdjunction C).homEquiv X.activeCat Y.activeCat).symm
      ((SplitDiagram.forget J C).map g) := by
  apply ((h.activeCat.lanAdjunction C).homEquiv X.activeCat Y.activeCat).injective
  erw [Equiv.apply_symm_apply, Adjunction.homEquiv_unit, lanAdjunction_unit,
    map_comp, ← assoc, h.normalizeLan_unit]
  exact
    ((SplitDiagram.forget J C).map_comp _ ((h.pull C).map _)).symm.trans
      (congrArg ((SplitDiagram.forget J C).map)
        (((h.splitExtensionAdj C).homEquiv_unit _ _ _).symm.trans (Equiv.apply_symm_apply _ g)))

lemma normalizeLan_jointPushout {I : Type} {J : I → Type}
    [∀ i, SmallCategory (J i)] [∀ i, HasProjections (J i)]
    {F : ∀ i, J i ⥤ K} (h : ∀ i, PreservesSlots (F i))
    {X Z : SplitDiagram K C} {W Y : ∀ i, SplitDiagram (J i) C}
    {t : ∀ i, W i ⟶ ((h i).pull C).obj X} {f : ∀ i, W i ⟶ Y i}
    {a : X ⟶ Z} {b : ∀ i, Y i ⟶ ((h i).pull C).obj Z}
    (s : JointPushout (fun i => (h i).pull C) t f a b) :
    JointPushout (fun i => (whiskeringLeft _ _ C).obj (h i).activeCat)
      (fun i => (SplitDiagram.forget (J i) C).map (t i))
      (fun i => (SplitDiagram.forget (J i) C).map (f i))
      ((SplitDiagram.forget K C).map a)
      (fun i => (SplitDiagram.forget (J i) C).map (b i)) := by
  apply (JointPushout.adjoint_iff (P := fun _ => 𝟭 _)
    (fun i => (h i).activeCat.lanAdjunction C)).mpr
  have H := ((JointPushout.adjoint_iff (P := fun _ => 𝟭 _)
    (fun i => (h i).splitExtensionAdj C)).mp s).map_id_jointPushout (SplitDiagram.forget K C)
  have H' := H.under_push
    (fun i => ((h i).normalizeLan C).app (W i))
    (fun i => ((h i).normalizeLan C).app (Y i))
    (fun i => (h i).normalizeLan_push (f i))
  erw [← funext (fun i => (h i).normalizeLan_desc (t i)),
    ← funext (fun i => (h i).normalizeLan_desc (b i))]
  exact H'

end PreservesSlots

end

end OAI.CategoryTheory.DG

/-! Along any family of `MatchingFactor`s, attach to X at all active translates. -/

namespace OAI.CategoryTheory.DG

noncomputable section

open _root_.CategoryTheory _root_.CategoryTheory.Category _root_.CategoryTheory.Limits

set_option backward.isDefEq.respectTransparency false

universe v v' u u'

open SplitDiagram MorphismProperty

variable {C : Type u} [Category.{v} C] [MonoidalCategory C] [SymmetricCategory C]

lemma SubsetIndex.inverse_app {I : Type} [Finite I]
    {R : SubsetDiagram I C} {V : SplitDiagram (SubsetIndex I) C} (f : R ⟶
        SubsetIndex.toSubsetDiagram V) (s : Set I) :
    ((((SubsetIndex.subsetDiagramEquiv I C).symm.toAdjunction).homEquiv _ _).symm f).app ⟨s⟩ =
      f.app s := by
  rw [Adjunction.homEquiv_counit]
  exact comp_id _

variable {J : Type} [SmallCategory J] [HasProjections J] {κ : Type}
variable [HasColimitsOfSize.{0, 0} C]

section
variable {I : κ → Type} [∀ i, Finite (I i)]
  {X Z : SplitDiagram J C}
  (P : ∀ i, SubsetProbe (I i) J)
  {R S : ∀ i, SubsetDiagram (I i) C}
  {t : ∀ i, R i ⟶ (P i).subsetDiagram X} {f : ∀ i, R i ⟶ S i}
  {a : X ⟶ Z} {b : ∀ i, S i ⟶ (P i).subsetDiagram Z}

lemma JointPushout.atSubset (h : JointPushout (fun i => (P i).subsetDiagramFunctor C) t f a b)
    (s : ∀ i, Set (I i))
    (hf : ∀ i y, y ≠ s i → IsIso ((f i).app y)) :
    JointPushout (fun i => (evaluation (ActiveCat J) C).obj ⟨(P i).obj (s i)⟩)
      (fun i => (t i).app (s i))
      (fun i => (f i).app (s i))
      ((forget J C).map a) (fun i => (b i).app (s i)) := by
  have h₁ := (JointPushout.adjoint_iff (P := fun i => (P i).preservesSlots.pull C)
    (fun i => (SubsetIndex.subsetDiagramEquiv (I i) C).symm.toAdjunction)).mp h
  have h₂ := PreservesSlots.normalizeLan_jointPushout (fun i => (P i).preservesSlots) h₁
  have h₃ := h₂.restrictIndex (fun i => ⟨⟨s i⟩⟩) (by
    rintro i ⟨⟨y⟩⟩ e
    exact hf i y (by rintro rfl; exact e rfl))
  erw [← funext (fun i => SubsetIndex.inverse_app (V := ((P i).preservesSlots.pull C).obj X) (t i)
        (s i)),
    ← funext (fun i => SubsetIndex.inverse_app (V := ((P i).preservesSlots.pull C).obj Z) (b i) (s i))]
  exact h₃

end

variable [HasLimitsOfSize.{0, 0} C]

lemma exists_matchingAttachment (X : SplitDiagram J C) (b : κ → MatchingFactor X) :
    Nonempty (MatchingAttachment X b) := by
  let P := fun i => (b i).subsetProbe
  choose S f k eqn tip away using fun i =>
    ((P i).subsetDiagram X).replaceOneSubset Set.univ Set.univ_nonempty (b i).obj (b i).inclusion (b i).split (b i).factor
  obtain ⟨Z, a, d, h⟩ := JointPushout.exists_jointPushout
    (fun i => (P i).extendAdj C) (fun i => 𝟙 ((P i).subsetDiagram X)) f
  let t (i : κ) : (b i).obj ⟶ Z.obj (P i).root :=
    (k i).hom ≫ (d i).app Set.univ
  refine ⟨⟨Z, a, t, ?_, ?_⟩⟩
  · refine (h.atSubset P _ away).relabel (fun _ => Iso.refl _) (fun i => (k i).symm)
      (fun _ => id_comp _) ?_ ?_
    · intro i
      rw [Iso.refl_hom, id_comp, ← eqn]
      rw [assoc, Iso.symm_hom, Iso.hom_inv_id, comp_id]
    · intro i
      exact (k i).inv_hom_id_assoc _
  · intro i
    have e : ((P i).subsetDiagramFunctor C).map a = f i ≫ d i :=
      (id_comp _).symm.trans (h.w i)
    dsimp only [t]
    erw [assoc, ← (d i).toMatching_naturality, ← assoc, tip, e, SubsetDiagram.comp_matching, assoc]

def attachMatching (X : SplitDiagram J C) (b : κ → MatchingFactor X) : MatchingAttachment X b :=
  (exists_matchingAttachment X b).some

def SubsetDiagram.isTerminal_matching_of_subsingleton {I : Type} (R : SubsetDiagram I C) {s : Set I}
    (h : ¬ s.Nontrivial) : IsTerminal (R.matching s) :=
  IsTerminal.ofUniqueHom
    (fun _ => R.lift {
      val := fun q => (h q.nontrivial).elim
      flip := fun q => (h q.nontrivial).elim
      coassoc := fun q => (h q.nontrivial).elim
    })
    (fun _ _ => R.hom_ext (fun q => (h q.nontrivial).elim))

end

end OAI.CategoryTheory.DG
