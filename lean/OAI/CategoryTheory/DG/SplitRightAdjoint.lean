import OAI.CategoryTheory.DG.MatchingPullback
import OAI.CategoryTheory.DG.PointwiseSplitExtension
import OAI.CategoryTheory.DG.SplitCofibrations

/-!
Right adjoints on subset diagrams assemble into a right adjoint to monoidal postcomposition on split
diagrams.
-/

namespace OAI.CategoryTheory.DG

noncomputable section

open _root_.CategoryTheory Category Functor Limits MonoidalCategory
universe v w u s

set_option backward.isDefEq.respectTransparency false

namespace AdjunctionFamily
variable {C : Type u} [Category.{v} C]

private lemma seqColimitClosed_terminal :
    SeqColimitClosed (fun x : C => Nonempty (IsTerminal x)) := by
  intro X c hc h
  let t := (h 0).some
  have : IsIso (c.ι.app 0) := by
    refine ⟨t.from _, t.hom_ext _ _, hc.hom_ext (fun n => ?_)⟩
    let f := homOfLE (Nat.zero_le n)
    rw [← c.w f, ← assoc, ← assoc]
    erw [(h n).some.hom_ext (_ ≫ X.map f) (𝟙 _), id_comp, comp_id]
  exact ⟨t.ofIso (asIso (c.ι.app 0))⟩

private def terminalFunctor [HasTerminal C] : PointedEndofunctor C where
  functor := (CategoryTheory.Functor.const C).obj (⊤_ C)
  point := {
    app := fun _ => terminal.from _
    naturality := fun _ _ _ => terminal.hom_ext _ _
  }

theorem hasTerminal {I : Type} {D : I → Type s} [∀ i, Category.{w} (D i)]
    [HasColimitsOfSize.{0, 0} C]
    (r : ∀ i, C ⥤ D i) [∀ i, (r i).IsRightAdjoint]
    [∀ i, PreservesColimitsOfShape ℕ (r i)] [∀ i, HasTerminal (D i)]
    (detect : ∀ ⦃x y : C⦄ (f : x ⟶ y), (∀ i, IsIso ((r i).map f)) → IsIso f) :
    HasTerminal C := by
  let j : AdjunctionFamily C D := ⟨r, _, fun i => Adjunction.ofIsRightAdjoint (r i)⟩
  let a := j.attach (fun _ => terminalFunctor)
  let t := a.iterate.functor
  have obs (x : C) (i : I) : Nonempty (IsTerminal ((r i).obj (t.obj x))) := by
    refine a.factorsThrough_stage (r i) seqColimitClosed_terminal x (fun n => ?_)
    obtain ⟨g, h⟩ := j.attach_factors (fun _ => terminalFunctor) ((a.stage n).obj x) i
    exact ⟨_, _, g, ⟨terminalIsTerminal⟩, h⟩
  have iso {x y : C} (f : t.obj x ⟶ t.obj y) : IsIso f := by
    refine detect f (fun i => ?_)
    exact ⟨(obs x i).some.from _, (obs x i).some.hom_ext .., (obs y i).some.hom_ext ..⟩
  let z := t.obj (⊥_ C)
  let inc (x : C) : z ⟶ t.obj x := t.map (initial.to x)
  have (x : C) : IsIso (inc x) := iso _

  let back (x : C) : x ⟶ z := a.iterate.point.app x ≫ inv (inc x)
  refine IsTerminal.hasTerminal (IsTerminal.ofUniqueHom back ?_)
  intro x f
  let g := coequalizer.π f (back x) ≫ a.iterate.point.app _
  have : IsIso g := iso _
  exact (cancel_mono g).mp (coequalizer.condition_assoc ..)

end AdjunctionFamily

variable {J K : Type} [SmallCategory J] [HasProjections J] [SmallCategory K] [HasProjections K]
  {C : Type u} [Category.{v} C] [MonoidalCategory C] [SymmetricCategory C]
  {D : Type s} [Category.{w} D] [MonoidalCategory D] [SymmetricCategory D]
  [HasColimitsOfSize.{0, 0} C] [HasColimitsOfSize.{0, 0} D]
  {I : Type} [Finite I]

namespace SplitExtensionAdjunction
open SplitDiagram

variable (L : C ⥤ D) [L.Braided] {F : J ⥤ K} (h : PreservesSlots F)

def restrict (Y : SplitDiagram K D) :
    CostructuredArrow (post K L) Y ⥤ CostructuredArrow (post J L) ((h.pull D).obj Y) :=
  CostructuredArrow.post _ (h.pull D) Y ⋙
    CostructuredArrow.pre (h.pull C) (post J L) ((h.pull D).obj Y)

variable [PreservesColimitsOfSize.{0, 0} L]

instance (Y : SplitDiagram K D) : PreservesColimitsOfShape ℕ (restrict L h Y) := by
  have : PreservesColimitsOfShape ℕ (restrict L h Y ⋙ CostructuredArrow.proj _ _) :=
    inferInstanceAs (PreservesColimitsOfShape ℕ (CostructuredArrow.proj (post K L) Y ⋙ h.pull C))
  exact preservesColimitsOfShape_of_reflects_of_preserves _ (CostructuredArrow.proj _ _)

private def homEquiv (X : SplitDiagram J C) (Y : SplitDiagram K D) :
    ((post K L).obj ((h.splitExtension C).obj X) ⟶ Y) ≃
      ((post J L).obj X ⟶ (h.pull D).obj Y) :=
  (Iso.homCongr (asIso ((h.extensionMate L).app X)).symm (.refl Y)).trans
    ((h.splitExtensionAdj D).homEquiv _ _)

private lemma homEquiv_apply {X : SplitDiagram J C} {Y : SplitDiagram K D}
    (e : (post K L).obj ((h.splitExtension C).obj X) ⟶ Y) :
    homEquiv L h X Y e =
      (post J L).map ((h.splitExtensionAdj C).unit.app X) ≫ (h.pull D).map e := by
  change (h.splitExtensionAdj D).homEquiv _ _ ((h.extensionMate L).app X ≫ e ≫ 𝟙 _) = _
  erw [comp_id, Adjunction.homEquiv_unit, (h.pull D).map_comp, ← assoc, h.extensionMate_unit L X]

instance (Y : SplitDiagram K D) : (restrict L h Y).IsRightAdjoint := by
  rw [isRightAdjoint_iff_hasInitial_structuredArrow]
  intro z
  let X := z.left
  let y : CostructuredArrow (post K L) Y :=
    .mk ((homEquiv L h X Y).symm z.hom)
  let start : StructuredArrow z (restrict L h Y) :=
    StructuredArrow.mk (Y := y) (CostructuredArrow.homMk ((h.splitExtensionAdj C).unit.app X)
      ((homEquiv_apply L h y.hom).symm.trans ((homEquiv L h X Y).apply_symm_apply _)))
  have step (t : StructuredArrow z (restrict L h Y)) : Nonempty (start ⟶ t) := by
    let i := ((h.splitExtensionAdj C).homEquiv X t.right.left).symm t.hom.left
    have η : (h.splitExtensionAdj C).unit.app X ≫ (h.pull C).map i = t.hom.left :=
      ((h.splitExtensionAdj C).homEquiv_unit _ _ i).symm.trans (Equiv.apply_symm_apply ..)
    refine ⟨StructuredArrow.homMk (CostructuredArrow.homMk i ?_)
      (CostructuredArrow.hom_ext _ _ η)⟩
    apply (homEquiv L h X Y).injective
    refine Eq.trans ?_ ((homEquiv L h X Y).apply_symm_apply z.hom).symm
    erw [homEquiv_apply, (h.pull D).map_comp]
    erw [← (post J L).map_comp_assoc _ ((h.pull C).map i), η]
    exact CostructuredArrow.w t.hom

  have uniq (t : StructuredArrow z (restrict L h Y)) (f g : start ⟶ t) : f = g := by
    apply StructuredArrow.hom_ext
    apply CostructuredArrow.hom_ext
    apply ((h.splitExtensionAdj C).homEquiv X t.right.left).injective
    erw [Adjunction.homEquiv_unit, Adjunction.homEquiv_unit]
    exact congrArg (fun k => k.left) ((StructuredArrow.w f).trans (StructuredArrow.w g).symm)
  exact (IsInitial.ofUniqueHom (fun t => (step t).some) (fun _ _ => uniq ..)).hasInitial

end SplitExtensionAdjunction

namespace SplitExtensionAdjunction
open SplitDiagram

variable (L : C ⥤ D) [L.Braided]

def restrictToSubsets (Y : SplitDiagram (SubsetIndex I) D) :
    CostructuredArrow (post (SubsetIndex I) L) Y ⥤
      CostructuredArrow (SubsetDiagram.post I L) ((SubsetIndex.subsetDiagramEquiv I D).functor.obj
          Y) :=
  CostructuredArrow.post _ (SubsetIndex.subsetDiagramEquiv I D).functor Y ⋙
    CostructuredArrow.pre (SubsetIndex.subsetDiagramEquiv I C).functor (SubsetDiagram.post I L)
      ((SubsetIndex.subsetDiagramEquiv I D).functor.obj Y)

instance (Y : SplitDiagram (SubsetIndex I) D) : (restrictToSubsets L Y).IsEquivalence := by
  unfold restrictToSubsets
  infer_instance

end SplitExtensionAdjunction

variable [HasLimitsOfSize.{0, 0} C] [HasLimitsOfSize.{0, 0} D]
  {L : C ⥤ D} [L.Braided]

namespace SplitDiagram

open SplitExtensionAdjunction

/-- The post functor lifts adjunctions in the left variable. -/
instance [L.IsLeftAdjoint] : (post J L).IsLeftAdjoint := by
  rw [isLeftAdjoint_iff_hasTerminal_costructuredArrow]
  intro Y
  let r :=
    fun x : J => restrict L (SubsetProbe.canonical x).preservesSlots Y ⋙ restrictToSubsets L _
  have term (x : J) :
      HasTerminal (CostructuredArrow (SubsetDiagram.post (Slot x) L) ((SubsetProbe.canonical x).subsetDiagram Y)) :=
    isLeftAdjoint_iff_hasTerminal_costructuredArrow.mp inferInstance _
  refine AdjunctionFamily.hasTerminal (D := fun x : J =>
    CostructuredArrow (SubsetDiagram.post (Slot x) L) ((SubsetProbe.canonical x).subsetDiagram Y)) r ?_
  intro a b f hf
  have app (x : J) : IsIso (f.left.app x) := by
    rw [← SubsetProbe.canonical_root x]
    have := hf x
    exact inferInstanceAs
      (IsIso ((CostructuredArrow.proj _ _ ⋙ SubsetDiagram.ev Set.univ).map ((r x).map f)))
  have : IsIso ((CostructuredArrow.proj _ _).map f) := iso_of_iso_apps f.left
  exact isIso_of_reflects_iso f (CostructuredArrow.proj _ _)

variable {R : D ⥤ C} (ad : L ⊣ R) {G : SplitDiagram J D ⥤ SplitDiagram J C}
  (g : post J L ⊣ G)

theorem matchingPullback_counit (P : SubsetProbe I J) (Y : SplitDiagram J D) :
    SubsetDiagram.MatchingPullback ad (X := P.subsetDiagram (G.obj Y))
      ((P.subsetDiagramFunctor D).map (g.counit.app Y)) := by
  have := ad.isLeftAdjoint
  exact SubsetDiagram.matchingPullback_of_terminal ad
    (IsTerminal.isTerminalObj (restrict L P.preservesSlots Y ⋙ restrictToSubsets L _) _
      (mkTerminalOfRightAdjoint _ g Y))

theorem matchingPullback_iso (Y : SplitDiagram J D) (x : J) (hx : arity x = 1) :
    IsIso (ad.homEquiv _ _ ((g.counit.app Y).app x)) := by
  rw [← SubsetProbe.canonical_root x] at hx ⊢
  rw [(SubsetProbe.canonical x).arity_obj] at hx
  exact (matchingPullback_counit ad g (SubsetProbe.canonical x) Y).singleton hx

section

variable [HasCofFactorization C] [HasCofFactorization D]
include ad g

attribute [local instance] SubsetDiagram.trivialFib_base

theorem AcyclicMatchingBelow.pullRight (r : trivialFib D ≤ (trivialFib C).inverseImage R)
    {p : ℕ → Prop} {Y} (hy : AcyclicMatchingBelow Y p) :
    AcyclicMatchingBelow (G.obj Y) p := by
  intro I _ P x hx hn
  exact MorphismProperty.of_isPullback
    ((matchingPullback_counit ad g P Y x hn.nonempty).flip) (r _ (hy P hx hn))

theorem AcyclicMatching.pullRight (r : trivialFib D ≤ (trivialFib C).inverseImage R)
    {Y} (hy : AcyclicMatching Y) :
    AcyclicMatching (G.obj Y) :=
  AcyclicMatchingBelow.acyclicMatching (AcyclicMatchingBelow.pullRight ad g r (hy.below _))

end

theorem matchingPullback_counit_iso [PreservesFiniteLimits L] [IsIso ad.counit] :
    IsIso g.counit := by
  have app (Y : SplitDiagram J D) (x : J) : IsIso ((g.counit.app Y).app x) := by
    rw [← SubsetProbe.canonical_root x]
    exact (matchingPullback_counit ad g (SubsetProbe.canonical x) Y).iso_app Set.univ
  have (Y : SplitDiagram J D) : IsIso (g.counit.app Y) := iso_of_iso_apps _
  exact NatIso.isIso_of_isIso_app _

end SplitDiagram

end

end OAI.CategoryTheory.DG
