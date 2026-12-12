import OAI.CategoryTheory.DG.AcyclicMatching
import OAI.CategoryTheory.DG.DerivedSplitExtension
import OAI.CategoryTheory.DG.ProjectiveCofibrations
import OAI.CategoryTheory.DG.SplitExtension

/-!
Cell attachments along subset probes give functorial cofibrant replacements and compute derived left
extensions of split diagrams.
-/

namespace OAI.CategoryTheory.DG

noncomputable section

open _root_.CategoryTheory _root_.CategoryTheory.Category _root_.CategoryTheory.Limits

set_option backward.isDefEq.respectTransparency false

universe v v' u u'

open MorphismProperty

namespace SplitDiagram

variable {J K : Type} [SmallCategory J] [HasProjections J] [SmallCategory K] [HasProjections K]
variable {C : Type u} [Category.{v} C] [MonoidalCategory C] [SymmetricCategory C]
variable {X Y : SplitDiagram J C}

theorem weakEq_forget_iff [Relative C] (f : X ⟶ Y) : WeakEq ((forget J C).map f) ↔ WeakEq f :=
  ⟨fun h x => h ⟨x⟩, fun h x => h x.underlying⟩

variable [HasColimitsOfSize.{0, 0} C]

theorem preservesConnectedColimits_forget : PreservesConnectedColimits (forget J C) :=
  fun _ _ _ => inferInstance

variable [HasCofFactorization C]

variable (J C) in
def underlyingCof : MorphismProperty (SplitDiagram J C) :=
  (cof _).inverseImage (forget J C)

def UnderlyingCofibrant (X : SplitDiagram J C) : Prop := underlyingCof J C (initial.to X)

theorem underlyingCof_app {f : X ⟶ Y} (hf : underlyingCof J C f) (x : J) : cof C (f.app x) :=
  cof_app (f := (forget J C).map f) hf ⟨x⟩

theorem cellular_underlyingCof : Cellular (underlyingCof J C) :=
  cellular_cof.pull preservesConnectedColimits_forget

instance : (underlyingCof J C).IsStableUnderRetracts := cellular_underlyingCof.retract

instance : IsStableUnderCoproducts.{0} (underlyingCof J C) := cellular_underlyingCof.coprod

instance : (underlyingCof J C).IsStableUnderCobaseChange := cellular_underlyingCof.push

instance : (underlyingCof J C).IsMultiplicative := by
  unfold underlyingCof
  infer_instance

theorem underlyingCofibrant_initial (hX : IsInitial X) : X.UnderlyingCofibrant := by
  have : IsIso (initial.to X) := by
    rw [initial.hom_ext (initial.to X) (initialIsInitial.uniqueUpToIso hX).hom]
    infer_instance
  exact (underlyingCof J C).of_isIso _

theorem UnderlyingCofibrant.target (hX : X.UnderlyingCofibrant) {f : X ⟶ Y}
    (hf : underlyingCof J C f) :
    Y.UnderlyingCofibrant := by
  unfold UnderlyingCofibrant
  rw [initial.hom_ext (initial.to Y) (initial.to X ≫ f)]
  exact (underlyingCof J C).comp_mem _ _ hX hf

theorem UnderlyingCofibrant.from (hY : Y.UnderlyingCofibrant) (hX : IsInitial X) (f : X ⟶ Y) :
    underlyingCof J C f := by
  rw [hX.hom_ext f ((hX.uniqueUpToIso initialIsInitial).hom ≫ initial.to Y)]
  exact (underlyingCof J C).comp_mem _ _ ((underlyingCof J C).of_isIso _) hY

theorem UnderlyingCofibrant.cofibrant_obj [CofibrantUnit C] (hX : X.UnderlyingCofibrant) (x : J) :
    Cofibrant (X.obj x) :=
  (initial_cofibrant_obj initialIsInitial x).target (underlyingCof_app hX x)

variable {u : K ⥤ J}

variable (J C) in
def objectwiseTrivialFib : MorphismProperty (SplitDiagram J C) :=
  fun _ _ f => ∀ x, trivialFib C (f.app x)

lemma objectwiseTrivialFib_forget :
    objectwiseTrivialFib J C = (trivialFib _).inverseImage (forget J C) := by
  ext _ _ f
  rw [inverseImage_iff, trivialFib_iff_app]
  exact ⟨fun h x => h x.underlying, fun h x => h ⟨x⟩⟩

lemma objectwiseTrivialFib_seq : (objectwiseTrivialFib J C).IsStableUnderColimitsOfShape ℕ := by
  rw [objectwiseTrivialFib_forget]
  exact stable_preserved ℕ _

variable [Relative C]

lemma underlyingCof_clean [LeftProper C] {A B : SplitDiagram J C} {i : X ⟶ Y} {f : X ⟶ A}
    {g : Y ⟶ B} {j : A ⟶ B}
    (sq : IsPushout i f g j) (hi : underlyingCof J C i) (hf : WeakEq f) :
    WeakEq g :=
  (weakEq_forget_iff _).mp (LeftProper.cobase (sq.map (forget J C)) hi
      ((weakEq_forget_iff _).mpr hf))

variable [CofCategory C]

omit [HasColimitsOfSize.{0, 0} C] in
lemma objectwiseTrivialFib_weakEq {f : X ⟶ Y} (hf : objectwiseTrivialFib J C f) : WeakEq f :=
  fun x => trivialFib_weakEq (hf x)

lemma saturated (f : X ⟶ Y) (h : IsIso (ho f)) : WeakEq f := by
  have : IsIso (derivedForget (ho f)) := by infer_instance
  rw [derivedForget_ho] at this
  exact (weakEq_forget_iff _).mp (CofCategory.sat _ this)

lemma cellular_trivial_underlyingCof : Cellular (underlyingCof J C ⊓ equivs _) := by
  have e : (underlyingCof J C ⊓ equivs _) =
      (cof _ ⊓ equivs _).inverseImage (forget J C) := by
    ext _ _ f
    exact and_congr Iff.rfl (weakEq_forget_iff f).symm
  rw [e]
  exact cellular_trivial.pull preservesConnectedColimits_forget

lemma trivial_underlyingCof_push :
    (underlyingCof J C ⊓ equivs _).IsStableUnderCobaseChange :=
  cellular_trivial_underlyingCof.push

end SplitDiagram

variable {I J : Type} [SmallCategory I] [SmallCategory J]
variable {C : Type u} [Category.{v} C] [HasCofFactorization C] [HasColimitsOfSize.{0, 0} C]

lemma SplitDiagram.preservesCof_lan (u : I ⥤ J) : PreservesCof (u.lan (H := C)) := by
  intro _ _ f hf _ _ p hp
  refine ((u.lanAdjunction C).hasLiftingProperty_iff f p).mpr (hf _ ?_)
  rw [trivialFib_iff_app]
  exact fun i => (trivialFib_iff_app _).mp hp (u.obj i)

lemma SplitDiagram.cof_discrete [IsDiscrete J] {X Y : J ⥤ C} (f : X ⟶ Y)
    (hf : ∀ j, cof C (f.app j)) : cof _ f := by
  intro A B p hp
  constructor
  intro a b s
  have (j : J) : HasLiftingProperty (f.app j) (p.app j) :=
    hf _ _ ((trivialFib_iff_app _).mp hp _)
  let sq (j : J) : CommSq (a.app j) (f.app j) (p.app j) (b.app j) :=
    ⟨NatTrans.congr_app s.w j⟩
  let k : Y ⟶ A := ⟨fun j => (sq j).lift, by
    intro i j g
    obtain rfl := IsDiscrete.eq_of_hom g
    obtain rfl := Subsingleton.elim g (𝟙 i)
    simp⟩
  exact ⟨⟨⟨k,
    by ext j; exact (sq j).fac_left,
    by ext j; exact (sq j).fac_right⟩⟩⟩

end

end OAI.CategoryTheory.DG

/-! ## Functorial `SplitDiagram` resolution -/

namespace OAI.CategoryTheory.DG

noncomputable section

open _root_.CategoryTheory _root_.CategoryTheory.Category _root_.CategoryTheory.Limits

set_option backward.isDefEq.respectTransparency false

universe v v' u u'

open MonoidalCategory MorphismProperty SplitDiagram

section transfer
variable {I : Type} {C : Type u} [Category.{v} C]
  {D : I → Type u'} [∀ i, Category.{v'} (D i)] (J : AdjunctionFamily C D)
  [HasColimitsOfSize.{0, 0} C]
  {m n : ∀ i, MorphismProperty (D i)}
  (d : ∀ i, FunctorialFactorizationData (m i) (n i))

local instance : HasColimitsOfSize.{0,0} (Arrow C) where
  has_colimits_of_shape _ _ := inferInstance

lemma AdjunctionFamily.seqColimitClosed_preimage (i : I) [PreservesColimitsOfShape ℕ (J.R i)]
    (P : MorphismProperty (D i))
    (h : SeqColimitClosed (fun g : Arrow (D i) => P g.hom))
    (s : n i ≤ P) (f : Arrow C) :
    P ((J.R i).map ((J.fixedTarget d).iterate.finish.app f)) := by
  have := preserves_mapArrow (J := ℕ) (J.R i)
  let e : (J.step d).iterate.functor.obj f ≅ Arrow.mk ((J.fixedTarget d).iterate.finish.app f) :=
    Arrow.isoMk (Iso.refl _) (asIso ((J.fixedTarget d).iterate.back.app f)) (by
      rw [Iso.refl_hom, id_comp]
      rfl)
  refine h.iso ((J.R i).mapArrow.mapIso e) ((J.step d).factorsThrough_stage _ h _ ?_)
  suffices ∀ g, FactorsThrough (fun w : Arrow (D i) => P w.hom)
      ((J.R i).mapArrow.map ((J.step d).point.app g)) from fun _ => this _
  intro g
  obtain ⟨p, e⟩ := J.arrows.attach_factors (fun i => PointedEndofunctor.ofFactor (d i)) g i
  exact ⟨_, _, p, s _ ((d i).hp _), e⟩

end transfer

variable {J K : Type} [SmallCategory J] [HasProjections J] [SmallCategory K] [HasProjections K]
variable {C : Type u} [Category.{v} C] [MonoidalCategory C] [SymmetricCategory C]
variable {X Y : SplitDiagram J C}
variable {I : Type} [Finite I]

instance : IsDiscrete (ActiveCat (SubsetIndex I)) where
  eq_of_hom f := ActiveCat.ext (SubsetIndex.eq_active f.active)
  subsingleton _ _ := ⟨fun _ _ => ActiveCat.Hom.ext (Subsingleton.elim _ _)⟩

variable [HasColimitsOfSize.{0, 0} C]

instance : HasColimitsOfSize.{0, 0} (SubsetDiagram I C) where
  has_colimits_of_shape _ _ :=
    Adjunction.hasColimitsOfShape_of_equivalence (SubsetIndex.subsetDiagramEquiv I C).inverse

section
variable {A : Type} [SmallCategory A] [IsConnected A]

instance (x : Set I) : PreservesColimitsOfShape A (SubsetDiagram.ev (C := C) x) :=
  inferInstanceAs (PreservesColimitsOfShape A ((SubsetIndex.subsetDiagramEquiv I C).inverse ⋙
    forget _ _ ⋙ (evaluation _ _).obj ⟨⟨x⟩⟩))

instance {u : K ⥤ J} (s : PreservesCuts u) : PreservesColimitsOfShape A (s.pull C) := by
  have : PreservesColimitsOfShape A (s.pull C ⋙ forget K C) := by
    change PreservesColimitsOfShape A (forget J C ⋙ (Functor.whiskeringLeft _ _ _).obj s.activeCat)
    infer_instance
  exact preservesColimitsOfShape_of_reflects_of_preserves _ (forget _ _)

instance (P : SubsetProbe I J) : PreservesColimitsOfShape A (P.subsetDiagramFunctor C) :=
  inferInstanceAs (PreservesColimitsOfShape A (P.preservesSlots.pull C ⋙
        (SubsetIndex.subsetDiagramEquiv I C).functor))

end

variable (C) in
def SubsetProbe.extend (P : SubsetProbe I J) : SubsetDiagram I C ⥤ SplitDiagram J C :=
  (SubsetIndex.subsetDiagramEquiv I C).inverse ⋙ P.preservesSlots.splitExtension C

variable (C) in
def SubsetProbe.extendAdj (P : SubsetProbe I J) : P.extend C ⊣ P.subsetDiagramFunctor C :=
  (SubsetIndex.subsetDiagramEquiv I C).symm.toAdjunction.comp (P.preservesSlots.splitExtensionAdj C)

variable (J C) in
def SplitDiagram.tests :
    AdjunctionFamily (SplitDiagram J C) (fun x : J => SubsetDiagram (Slot x) C) where
  R x := (SubsetProbe.canonical x).subsetDiagramFunctor C
  L x := (SubsetProbe.canonical x).extend C
  adj x := (SubsetProbe.canonical x).extendAdj C

instance (x : J) : PreservesColimitsOfShape ℕ ((tests J C).R x) :=
  inferInstanceAs (PreservesColimitsOfShape ℕ ((SubsetProbe.canonical x).subsetDiagramFunctor C))

variable [HasCofFactorization C]
section
variable {u : J ⥤ K} (h : PreservesSlots u) {f : X ⟶ Y}

theorem PreservesSlots.underlyingCof_splitExtension (hf : underlyingCof J C f) :
    underlyingCof K C ((h.splitExtension C).map f) :=
  IsStableUnderCobaseChange.of_isPushout (P := cof _) (h.normalizeLan_push f).flip
    ((SplitDiagram.preservesCof_lan _).map hf)

theorem SplitDiagram.UnderlyingCofibrant.splitExtension (hX : X.UnderlyingCofibrant) :
    ((h.splitExtension C).obj X).UnderlyingCofibrant :=
  (underlyingCofibrant_initial (initialIsInitial.isInitialObj (h.splitExtension C) _)).target
    (h.underlyingCof_splitExtension (f := initial.to X) hX)

theorem PreservesSlots.trivial_splitExtension [Relative C] [CofCategory C]
    (hf : underlyingCof J C f) (wf : WeakEq f) :
    WeakEq ((h.splitExtension C).map f) := by
  have := CofCategory.push (C := ActiveCat K ⥤ C)
  exact (weakEq_forget_iff _).mp (IsStableUnderCobaseChange.of_isPushout
    (P := cof _ ⊓ equivs _) (h.normalizeLan_push f).flip
    ⟨(SplitDiagram.preservesCof_lan _).map hf,
      (preservesTrivialCof_lan _).weakEq hf ((weakEq_forget_iff _).mpr wf)⟩).2

end

section
variable {R S : SubsetDiagram I C} {f : R ⟶ S}

lemma SubsetIndex.underlyingCof_fromSubsetDiagram (hf : SubsetDiagram.pointwiseCof I C f) :
    underlyingCof (SubsetIndex I) C ((SubsetIndex.subsetDiagramEquiv I C).inverse.map f) :=
  SplitDiagram.cof_discrete _ (fun x => hf x.underlying.val)

lemma SubsetProbe.underlyingCof_extend (P : SubsetProbe I J)
    (hf : SubsetDiagram.pointwiseCof I C f) :
    underlyingCof J C ((P.extend C).map f) :=
  P.preservesSlots.underlyingCof_splitExtension (SubsetIndex.underlyingCof_fromSubsetDiagram hf)

lemma SubsetProbe.trivial_extend [Relative C] [CofCategory C] (P : SubsetProbe I J)
    (hf : SubsetDiagram.pointwiseCof I C f) (wf : WeakEq f) :
    WeakEq ((P.extend C).map f) :=
  P.preservesSlots.trivial_splitExtension (SubsetIndex.underlyingCof_fromSubsetDiagram hf)
    (fun x => wf x.val)

end

namespace SplitDiagram

lemma tests_preserve :
    (tests J C).LeftPreserves (fun x => SubsetDiagram.pointwiseCof (Slot x) C)
      (underlyingCof J C) :=
  fun x _ _ _ hf => (SubsetProbe.canonical x).underlyingCof_extend hf

variable [HasLimitsOfSize.{0, 0} C]

variable (C) in
private def subsetDiagramFact (x : J) :
    FunctorialFactorizationData (SubsetDiagram.pointwiseCof (Slot x) C)
      (SubsetDiagram.matchingTrivialFib (Slot x) C) :=
  functorialFactorizationData _ _

variable [MatchingAcyclicity C]

variable (J C) in

def factorization : FunctorialFactorizationData (underlyingCof J C) (objectwiseTrivialFib J C) :=
  ((tests J C).fixedTarget (subsetDiagramFact C)).iterate.factor _ _
    ((tests J C).left_iterate (subsetDiagramFact C) cellular_underlyingCof tests_preserve) (by
      intro f x
      let P := (trivialFib C).inverseImage (SubsetDiagram.ev (I := Slot x) Set.univ)
      have : P.IsStableUnderColimitsOfShape ℕ := stable_preserved ℕ _
      rw [← SubsetProbe.canonical_root x]
      exact (tests J C).seqColimitClosed_preimage (subsetDiagramFact C) x P
        (seqColimitClosed_arrow P)
        (fun _ _ _ hf => SubsetDiagram.matchingTrivialFib_trivialFib_app hf Set.univ) f)

variable (J C) in
def replacement : SplitDiagram J C ⥤ SplitDiagram J C :=
  CofibrantReplacement.withFact (factorization J C)

def augmentation : replacement J C ⟶ 𝟭 _ := CofibrantReplacement.toId (factorization J C)

theorem underlyingCofibrant_replacement (X : SplitDiagram J C) :
    ((replacement J C).obj X).UnderlyingCofibrant :=
  CofibrantReplacement.good (factorization J C) _

theorem objectwiseTrivialFib_augmentation (X : SplitDiagram J C) :
    objectwiseTrivialFib J C (augmentation.app X) :=
  CofibrantReplacement.aug (factorization J C) _

section
variable [PreservesFiniteLimits (colim (J := ℕ) (C := C))]
  [PreservesColimitsOfShape ℕ (tensor C)]

lemma matchingTrivialFib_factorization (f : Arrow (SplitDiagram J C)) :
    matchingTrivialFib J C ((factorization J C).p.app f) :=
  matchingTrivialFib_of_at fun x => (tests J C).seqColimitClosed_preimage (subsetDiagramFact C) x _
    SubsetDiagram.seqClosed_matchingTrivialFib le_rfl f

lemma matchingTrivialFib_augmentation (X : SplitDiagram J C) :
    matchingTrivialFib J C (augmentation.app X) :=
  matchingTrivialFib_factorization (Arrow.mk (initial.to X))

end

variable [Relative C] [CofCategory C]

theorem cofibrationAxioms : CofibrationAxioms (underlyingCof J C) where
  trivial := trivial_underlyingCof_push
  factor := by
    let d := (factorization J C).ofLE le_rfl
      (show objectwiseTrivialFib J C ≤ equivs _ from fun _ _ _ hf => objectwiseTrivialFib_weakEq hf)
    exact ⟨fun f => ⟨d.factorizationData f⟩⟩

theorem weakEq_augmentation (X : SplitDiagram J C) : WeakEq (augmentation.app X) :=
  objectwiseTrivialFib_weakEq (objectwiseTrivialFib_augmentation X)

instance (X : SplitDiagram J C) : IsIso (ho (augmentation.app X)) :=
  (weakEq_augmentation X).isIso

lemma homotopical_replacement : Homotopical (replacement J C) :=
  (homotopical_of_nat augmentation weakEq_augmentation).mpr homotopical_id

theorem reflect_derivedEval (f : DerivedHom X Y) (hf : ∀ x, IsIso (derivedEval x f)) : IsIso f :=
  SplitDiagram.cofibrationAxioms.reflect (fun x => (derivedEval x).functor) (by
    intro _ _ g h x
    apply CofCategory.sat
    rw [← derivedEval_ho]
    exact h x) f hf

theorem reflect_derivedForget (f : DerivedHom X Y) (hf : IsIso (derivedForget f)) : IsIso f := by
  refine reflect_derivedEval _ (fun x => ?_)
  change IsIso (hoEval ⟨x⟩ (derivedForget f))
  infer_instance

variable {D : Type u'} [Category.{v'} D] [Relative D]
  (L : SplitDiagram J C ⥤ D)
  (hL : ∀ ⦃X Y : SplitDiagram J C⦄, X.UnderlyingCofibrant → ∀ ⦃f : X ⟶ Y⦄,
    underlyingCof J C f → WeakEq f → WeakEq (L.map f))

include hL

theorem homotopical_from_replacement :
    Homotopical (replacement J C ⋙ L) :=
  fun _ _ _ hf => SplitDiagram.cofibrationAxioms.brown L hL (underlyingCofibrant_replacement _)
    (underlyingCofibrant_replacement _) (homotopical_replacement hf)

theorem UnderlyingCofibrant.universalArrow {R : D ⥤ SplitDiagram J C} (adj : L ⊣ R)
    (d : Homotopical R) (hX : X.UnderlyingCofibrant) :
    UniversalArrow d.hoAction (ho (adj.unit.app X)) :=
  universalArrow_unit adj d augmentation weakEq_augmentation (homotopical_from_replacement L hL)
    (SplitDiagram.cofibrationAxioms.brown L hL (underlyingCofibrant_replacement _) hX
        (weakEq_augmentation _))

end SplitDiagram

variable [HasLimitsOfSize.{0, 0} C] [MatchingAcyclicity C] [Relative C] [CofCategory C]
variable {u : J ⥤ K} (h : PreservesSlots u)

theorem SplitDiagram.UnderlyingCofibrant.derivedUniversal (hX : X.UnderlyingCofibrant) :
    h.DerivedUniversal (ho ((h.splitExtensionAdj C).unit.app X)) :=
  hX.universalArrow _ (fun _ _ _ _ => h.trivial_splitExtension) (h.splitExtensionAdj C) _

namespace PreservesSlots

def derivedUnit (X : SplitDiagram J C) :
    DerivedHom X (h.pullObj ((h.splitExtension C).obj ((replacement J C).obj X))) :=
  inv (ho (augmentation.app X)) ≫ ho ((h.splitExtensionAdj C).unit.app _)

theorem derivedUniversal_derivedUnit (X : SplitDiagram J C) :
    h.DerivedUniversal (h.derivedUnit X) :=
  ((underlyingCofibrant_replacement X).derivedUniversal h).pre _

theorem exists_derivedUniversal (X : SplitDiagram J C) :
    ∃ (Y : SplitDiagram K C) (f : DerivedHom X (h.pullObj Y)), h.DerivedUniversal f :=
  ⟨_, _, h.derivedUniversal_derivedUnit X⟩

end PreservesSlots

end

end OAI.CategoryTheory.DG

/-! ## Extra lifting property -/

namespace OAI.CategoryTheory.DG

noncomputable section

open _root_.CategoryTheory _root_.CategoryTheory.Category

set_option backward.isDefEq.respectTransparency false

universe v v' u u'

open Limits MorphismProperty

namespace SplitDiagram

variable {J : Type} [SmallCategory J] [HasProjections J]
  {C : Type u} [Category.{v} C] [MonoidalCategory C] [SymmetricCategory C]
  [HasColimitsOfSize.{0, 0} C] [HasCofFactorization C]
  [HasLimitsOfSize.{0, 0} C]

lemma tests_preserve_llp :
    (tests J C).LeftPreserves (fun x => SubsetDiagram.pointwiseCof (Slot x) C)
      (matchingTrivialFib J C).llp :=
  fun x _ _ g hg _ _ f hf =>
    (((tests J C).adj x).hasLiftingProperty_iff g f).mpr
      (SubsetDiagram.pointwiseCof_matchingTrivialFib hg (hf (SubsetProbe.canonical x)))

variable [MatchingAcyclicity C]

lemma llp_factorization (f : Arrow (SplitDiagram J C)) :
    (matchingTrivialFib J C).llp ((factorization J C).i.app f) :=
  (tests J C).left_iterate
    (fun x => functorialFactorizationData (SubsetDiagram.pointwiseCof (Slot x) C)
        (SubsetDiagram.matchingTrivialFib (Slot x) C))
    (cellular_llp _) tests_preserve_llp f

lemma llp_replacement (X : SplitDiagram J C) :
    (matchingTrivialFib J C).llp (initial.to ((replacement J C).obj X)) := by
  have h : (matchingTrivialFib J C).llp (_ : ⊥_ (SplitDiagram J C) ⟶ (replacement J C).obj X) :=
    llp_factorization (Arrow.mk (initial.to X))
  convert h using 1
  exact Subsingleton.elim ..

end SplitDiagram

end

end OAI.CategoryTheory.DG

namespace OAI.CategoryTheory.DG

noncomputable section

open _root_.CategoryTheory _root_.CategoryTheory.Category _root_.CategoryTheory.Limits

set_option backward.isDefEq.respectTransparency false

universe v v' u u'

open SplitDiagram

variable {C : Type u} [Category.{v} C] [Relative C] [MonoidalCategory C] [SymmetricCategory C]
  {J K L : Type} [SmallCategory J] [SmallCategory K] [SmallCategory L]
  [HasProjections J] [HasProjections K] [HasProjections L]
  {u : J ⥤ K} {v : K ⥤ L}
  {X : SplitDiagram J C} {Y : SplitDiagram K C} {Z : SplitDiagram L C}

variable [HasColimitsOfSize.{0, 0} C] [HasCofFactorization C] [CofCategory C] [LeftProper C]
variable (h : PreservesSlots u)

lemma PreservesSlots.underlyingMap_unit_extend {X' : SplitDiagram J C} {f : X ⟶ X'}
    (hf : underlyingCof J C f)
    (hx : IsLan h.activeCat (h.underlyingMap (ho ((h.splitExtensionAdj C).unit.app X)))) :
    IsLan h.activeCat (h.underlyingMap (ho ((h.splitExtensionAdj C).unit.app X'))) := by
  let R := (Functor.whiskeringLeft _ _ C).obj h.activeCat
  let d : Homotopical R := fun _ _ _ hw x => hw (h.activeCat.obj x)
  have e (V : SplitDiagram J C) : h.underlyingMap (ho ((h.splitExtensionAdj C).unit.app V)) =
      ho ((h.activeCat.lanAdjunction C).unit.app V.activeCat ≫ R.map ((h.normalizeLan C).app V)) := by
    rw [Functor.lanAdjunction_unit, PreservesCuts.underlyingMap_ho, ← h.normalizeLan_unit]
    rfl
  rw [e X] at hx
  rw [e X']
  exact (preservesTrivialCof_lan h.activeCat).universalArrow_push (h.activeCat.lanAdjunction C) d
    (h.normalizeLan_push f) hf hx

lemma SplitDiagram.UnderlyingCofibrant.isLan (m : h.InitialLan C) (hx : X.UnderlyingCofibrant) :
    IsLan h.activeCat (h.underlyingMap (ho ((h.splitExtensionAdj C).unit.app X))) :=
  h.underlyingMap_unit_extend hx
    (m initialIsInitial (initialIsInitial.isInitialObj (h.splitExtension C) _) _)

variable [HasLimitsOfSize.{0, 0} C] [MatchingAcyclicity C]

lemma PreservesSlots.detectsDerivedExtension (m : h.InitialLan C) :
    h.DetectsDerivedExtension C := by
  refine PreservesCuts.DetectsDerivedExtension.of_exists (fun _ _ f => reflect_derivedForget f)
    (fun X =>
    ⟨_, _, h.derivedUniversal_derivedUnit X, ?_⟩)
  rw [PreservesSlots.derivedUnit, PreservesCuts.underlyingMap, HoAction.comp]
  exact ((underlyingCofibrant_replacement X).isLan h m).pre _

end

end OAI.CategoryTheory.DG
