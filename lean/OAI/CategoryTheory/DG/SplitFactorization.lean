import OAI.CategoryTheory.DG.InvarianceUnderRestriction
import OAI.CategoryTheory.DG.MarkedFamily
import OAI.CategoryTheory.DG.SmallSlotModel
import OAI.CategoryTheory.DG.TransportedFactorization

/-!
Cofibration structures and equivariant resolutions of split diagrams extend from small to
essentially small shapes.
-/

namespace OAI.CategoryTheory.DG

noncomputable section

set_option backward.isDefEq.respectTransparency false

open _root_.CategoryTheory Category Limits MorphismProperty MonoidalCategory
universe u v w

variable {C : Type u} [Category.{v} C]

lemma seq_of_seqColimitClosed_arrow {N : MorphismProperty C}
    (h : SeqColimitClosed (fun f : CategoryTheory.Arrow C => N f.hom)) :
    N.IsStableUnderColimitsOfShape ℕ where
  condition F G c d hc hd f hf a e := by
    let X : ℕ ⥤ CategoryTheory.Arrow C := {
      obj := fun i => CategoryTheory.Arrow.mk (f.app i)
      map := fun t => CategoryTheory.Arrow.homMk (F.map t) (G.map t) (f.naturality t)
      map_id := fun i => CategoryTheory.Arrow.hom_ext _ _ (F.map_id _) (G.map_id _)
      map_comp := fun t u => CategoryTheory.Arrow.hom_ext _ _ (F.map_comp ..) (G.map_comp ..)
    }
    let y : Cocone X := {
      pt := CategoryTheory.Arrow.mk a
      ι := {
        app := fun i => CategoryTheory.Arrow.homMk (c.ι.app i) (d.ι.app i) (e i)
        naturality := fun _ _ t => CategoryTheory.Arrow.hom_ext _ _
          (c.ι.naturality t) (d.ι.naturality t)
      }
    }
    exact h (c := y) (arrowColimit hc hd) hf

variable {J : Type} [SmallCategory J] [HasProjections J]

namespace SplitDiagram

variable [MonoidalCategory C] [SymmetricCategory C] [HasCofFactorization C]
    [HasLimitsOfSize.{0, 0} C] [HasColimitsOfSize.{0, 0} C]
    [PreservesFiniteLimits (colim (J := ℕ) (C := C))]
    [PreservesColimitsOfShape ℕ (tensor C)]

lemma matchingTrivialFib_seq : (matchingTrivialFib J C).IsStableUnderColimitsOfShape ℕ := by
  constructor
  intro _ _ _ _ hc hd f hf a e I _ P
  have :=
    seq_of_seqColimitClosed_arrow (N := SubsetDiagram.matchingTrivialFib I C)
      SubsetDiagram.seqClosed_matchingTrivialFib
  have := stable_preserved (M := SubsetDiagram.matchingTrivialFib I C) ℕ (P.subsetDiagramFunctor C)
  exact IsStableUnderColimitsOfShape.condition
    (W := (SubsetDiagram.matchingTrivialFib I C).inverseImage (P.subsetDiagramFunctor C))
    _ _ _ _ hc hd f (fun n => hf n P) a e

variable [MatchingAcyclicity C]

@[implicit_reducible]
def cofFactorization : HasCofFactorization (SplitDiagram J C) where
  tf := matchingTrivialFib J C
  seq := matchingTrivialFib_seq
  factor := ⟨⟨{ factorization J C with hi := llp_factorization, hp := matchingTrivialFib_factorization }⟩⟩

attribute [local instance] cofFactorization

lemma cof_le_underlyingCof : cof (SplitDiagram J C) ≤ underlyingCof J C := by
  intro X Y f hf
  let m := (factorization J C).factorizationData f
  have := hf m.p (matchingTrivialFib_factorization (CategoryTheory.Arrow.mk f))
  exact IsStableUnderRetracts.of_retract (RetractArrow.ofLeftLiftingProperty m.fac) m.hi

variable [Relative C]

lemma cofCategory [CofCategory C] : CofCategory (SplitDiagram J C) := by
  refine cofCategory_detect (D := fun _ : Unit => ActiveCat J ⥤ C) (fun _ => forget J C)
    (fun _ => preservesConnectedColimits_forget) ?_ (fun _ _ _ => matchingTrivialFib_weakEq) (fun _ => cof_le_underlyingCof)
  exact fun _ _ f => (weakEq_forget_iff f).symm.trans ⟨fun w _ => w, fun w => w ()⟩

lemma leftProper [LeftProper C] : LeftProper (SplitDiagram J C) :=
  ⟨fun sq hi => underlyingCof_clean sq (cof_le_underlyingCof _ hi)⟩

end SplitDiagram

namespace DiagramMarks

attribute [local instance] DGCat.relativeDK SplitDiagram.cofFactorization SplitDiagram.cofCategory
  SplitDiagram.leftProper

variable [HasCofFactorization DG.DGCat] [HasLimitsOfSize.{0, 0} DG.DGCat]
  [HasColimitsOfSize.{0, 0} DG.DGCat]
    [PreservesFiniteLimits (colim (J := ℕ) (C := DG.DGCat))]
    [PreservesColimitsOfShape ℕ (tensor DG.DGCat)]
    [MatchingAcyclicity DG.DGCat] [CofCategory DG.DGCat] [LeftProper DG.DGCat]

/-- Thus every path into Z is represented by a literal marked cospan and equality is the zigzag
relation on cospans. -/
theorem stable {ι : Type w} {x : ι → J} {Z : DiagramMarks x} (h : Z.base.UnderlyingCofibrant) :
    RightRoof.AdmitsFractions Z := by
  apply MarkedFamily.stable (preservesDK x)
  intro X Y f wf
  refine SplitDiagram.underlyingCof_clean (.of_coprod_inl_with_id f Z.base) ?_ wf
  exact MorphismProperty.of_isPushout (.of_hasBinaryCoproduct' X Z.base) h

end DiagramMarks

end

end OAI.CategoryTheory.DG

namespace OAI.CategoryTheory.DG

noncomputable section

set_option backward.isDefEq.respectTransparency false

open _root_.CategoryTheory Functor Category Limits

open SplitDiagram

universe v v' u u'
variable {J : Type u} [Category.{v} J] [HasProjections J]
  {C : Type u'} [Category.{v'} C]
  [MonoidalCategory C] [SymmetricCategory C]

namespace SmallSlotModel

variable (r : SmallSlotModel J)

lemma weakEq_restrict_iff [Relative C] {X Y : SplitDiagram J C} (a : X ⟶ Y) :
    WeakEq ((r.restrict C).map a) ↔ WeakEq a :=
  r.preservesSlots.weakEq_pull_iff a

variable [HasLimitsOfSize.{0, 0} C] [HasColimitsOfSize.{0, 0} C] [HasCofFactorization C]

include r in
omit [HasLimitsOfSize.{0, 0} C] in
lemma cellular_trivial_projectiveCof [Relative C] [CofCategory C] :
    Cellular (projectiveCof J C ⊓ equivs _) := by
  have := r.colimits C
  have eq : projectiveCof J C ⊓ equivs _ =
      (underlyingCof r.Index C ⊓ equivs _).inverseImage (r.restrict C) := by
    ext _ _ f
    exact and_congr (r.underlyingCof_restrict f).symm (r.weakEq_restrict_iff f).symm
  rw [eq]
  exact cellular_trivial_underlyingCof.pull (fun _ _ _ => inferInstance)

variable {F : C ⥤ C} (η : 𝟭 C ⟶ F)

def resolution : PointedEndofunctor (SplitDiagram J C) where
  functor := r.restrict C ⋙ resolveDiagram r.Index η ⋙ (r.restrict C).inv
  point := (r.restrict C).asEquivalence.unitIso.hom ≫
    whiskerRight (whiskerLeft (r.restrict C) (resolutionUnit η)) (r.restrict C).inv

def resolutionIso (X : SplitDiagram J C) :
    (r.restrict C).obj ((r.resolution η).functor.obj X) ≅
    (resolveDiagram r.Index η).obj ((r.restrict C).obj X) :=
  (r.restrict C).asEquivalence.counitIso.app _

lemma resolution_comm (X : SplitDiagram J C) :
    (r.restrict C).map ((r.resolution η).point.app X) ≫ (r.resolutionIso η X).hom =
      (resolutionUnit η).app ((r.restrict C).obj X) := by
  let e := (r.restrict C).asEquivalence
  change e.functor.map (e.unitIso.hom.app X ≫
    e.inverse.map ((resolutionUnit η).app (e.functor.obj X))) ≫ e.counitIso.hom.app _ = _
  rw [Functor.map_comp, assoc, ← Functor.comp_map e.inverse, e.counitIso.hom.naturality,
    ← assoc]
  erw [e.functor_unitIso_comp X]
  exact id_comp _

lemma projectiveCof_resolution (X : SplitDiagram J C) :
    projectiveCof J C ((r.resolution η).point.app X) := by
  rw [← r.underlyingCof_restrict, ← (underlyingCof r.Index C).cancel_right_of_respectsIso _
    (r.resolutionIso η X).hom, r.resolution_comm]
  exact underlyingCof_resolutionUnit η _

section
variable [MatchingAcyclicity C] [Relative C] [CofCategory C] [RelativeTensor C]
  (w : WeakEq η) {X : SplitDiagram J C}
include w

lemma weakEq_resolution (h : X.Segal) : WeakEq ((r.resolution η).point.app X) := by
  rw [← r.weakEq_restrict_iff, ← (WeakEq.iso (r.resolutionIso η X).hom).left, r.resolution_comm]
  exact weakEq_resolutionUnit η w (h.pull r.preservesSlots.toPreservesCuts)

lemma single_resolution (h : X.Segal)
    (P : C → Prop) (good : ∀ c, P (F.obj c))
    (back : ∀ ⦃a b : C⦄ ⦃f : a ⟶ b⦄, trivialFib C f → P b → P a)
    (forward : ∀ ⦃a b : C⦄ ⦃f : a ⟶ b⦄, WeakEq f → P a → P b)
    {x : J} (hx : arity x = 1) :
    P (((r.resolution η).functor.obj X).obj x) := by
  have hf := Active.fromIso (r.inclusion.objObjPreimageIso x).hom
  have := ((r.resolution η).functor.obj X).map_iso hf
  refine forward (WeakEq.iso (((r.resolution η).functor.obj X).map hf))
    (forward (WeakEq.iso (r.resolutionIso η X).inv (r.inclusion.objPreimage x))
      (resolveDiagram_single η w (h.pull r.preservesSlots.toPreservesCuts) P good back forward ?_))
  rwa [← r.preservesSlots.arity_obj, arity_iso (r.inclusion.objObjPreimageIso x)]

end

section
variable [PreservesFiniteLimits (colim (J := ℕ) (C := C))]
  [PreservesColimitsOfShape ℕ (MonoidalCategory.tensor C)]

lemma acyclicMatching_resolution (X : SplitDiagram J C) :
    ((r.resolution η).functor.obj X).AcyclicMatching :=
  (r.preservesSlots.acyclicMatching_pull_iff _).mp
    ((acyclicMatching_resolveDiagram η _).of_iso (r.resolutionIso η X).symm)

include r in
lemma seqColimitClosed_acyclicMatching :
    SeqColimitClosed (fun X : SplitDiagram J C => X.AcyclicMatching) := by
  intro _ _ hc k
  exact (r.preservesSlots.acyclicMatching_pull_iff _).mp
    (SplitDiagram.seqColimitClosed_acyclicMatching
    (isColimitOfPreserves (r.restrict C) hc)
    (fun n => (k n).pull r.preservesSlots))

end

variable (t : MonoidalInvolution C) (i : CutInvolution J)

def equivariantResolution : PointedEndofunctor (t.diagramInvolution i).EquivariantObj := by
  have := r.colimits C
  exact (t.diagramInvolution i).iterateAttachment (r.resolution η)

section
variable [PreservesFiniteLimits (colim (J := ℕ) (C := C))]
  [PreservesColimitsOfShape ℕ (MonoidalCategory.tensor C)]

lemma acyclicMatching_equivariantResolution (X : (t.diagramInvolution i).EquivariantObj) :
    ((r.equivariantResolution η t i).functor.obj X).obj.AcyclicMatching := by
  have := r.colimits C
  exact (t.diagramInvolution i).iterateAttachment_finishes (r.resolution η)
    r.seqColimitClosed_acyclicMatching (r.acyclicMatching_resolution η) X

end

variable (s : t.toInvolutionData.Preserves (trivialFib C))
include s

lemma projectiveCof_equivariantResolution (X : (t.diagramInvolution i).EquivariantObj) :
    projectiveCof J C ((r.equivariantResolution η t i).point.app X).hom := by
  have := r.colimits C
  exact (t.diagramInvolution i).iterateAttachment_cell (r.resolution η) r.cellular_projectiveCof
    (preserves_projectiveCof t i s) (fun _ => True) (by intros; trivial)
    (fun _ => r.projectiveCof_resolution η _) trivial

variable [MatchingAcyclicity C] [Relative C] [CofCategory C] [RelativeTensor C]
  (d : Homotopical t.R) (w : WeakEq η)
include d w

lemma weakEq_equivariantResolution {X : (t.diagramInvolution i).EquivariantObj} (h : X.obj.Segal) :
    WeakEq ((r.equivariantResolution η t i).point.app X).hom := by
  have := r.colimits C
  exact ((t.diagramInvolution i).iterateAttachment_cell (r.resolution η)
      r.cellular_trivial_projectiveCof
    ((preserves_projectiveCof t i s).inf (fun _ _ _ hf => t.homotopical_diagramInvolution i d hf))
    (fun Y => Y.Segal)
    (fun m h => ((segalBelow_iff_weakEq m.2 _).mp (h.below _)).segal)
    (fun h => ⟨r.projectiveCof_resolution η _, r.weakEq_resolution η w h⟩) h).2

lemma single_equivariantResolution {X : (t.diagramInvolution i).EquivariantObj} (h : X.obj.Segal)
    (P : C → Prop) (good : ∀ c, P (F.obj c))
    (back : ∀ ⦃a b : C⦄ ⦃f : a ⟶ b⦄, trivialFib C f → P b → P a)
    (forward : ∀ ⦃a b : C⦄ ⦃f : a ⟶ b⦄, WeakEq f → P a → P b)
    {x : J} (hx : arity x = 1) :
    P (((r.equivariantResolution η t i).functor.obj X).obj.obj x) := by
  have := r.colimits C
  have hw := r.weakEq_equivariantResolution η t i s d w h
  obtain ⟨g, hg⟩ := (t.diagramInvolution i).iterateAttachment_factors (r.resolution η) X
  have e : WeakEq g := ((r.weakEq_resolution η w h).right).mp (hg.symm ▸ hw)
  exact forward (e x) (r.single_resolution η w h P good back forward hx)

end SmallSlotModel

end

end OAI.CategoryTheory.DG

namespace OAI.CategoryTheory.DG

noncomputable section

set_option backward.isDefEq.respectTransparency false

open _root_.CategoryTheory Limits Category SplitDiagram

universe v u v' u' v'' u''
variable {J : Type u} [Category.{v} J] [HasProjections J]
  {K : Type u'} [Category.{v'} K] [HasProjections K]
  {C : Type u''} [Category.{v''} C] [MonoidalCategory C] [SymmetricCategory C]

section track

variable [HasLimitsOfSize.{0, 0} C] [HasColimitsOfSize.{0, 0} C] [HasCofFactorization C]
    [PreservesFiniteLimits (colim (J := ℕ) (C := C))]
    [PreservesColimitsOfShape ℕ (MonoidalCategory.tensor C)] [MatchingAcyclicity C]

attribute [local instance] SplitDiagram.cofFactorization SplitDiagram.cofCategory
  SplitDiagram.leftProper

lemma PreservesSlots.matchingTrivialFib_pull_iff {F : J ⥤ K} (t : PreservesSlots F) [F.EssSurj]
    {X Y : SplitDiagram K C} (f : X ⟶ Y) :
    matchingTrivialFib J C ((t.pull C).map f) ↔ matchingTrivialFib K C f := by
  refine ⟨fun h I _ P => ?_, fun g => matchingTrivialFib_pull g t⟩
  obtain ⟨Q, ⟨e⟩⟩ := t.lift_subsetProbe P (F.objObjPreimageIso _)
  let iso := (Q.preservesSlots.comp t).pullPair P.preservesSlots.toPreservesCuts e (C := C)
  have k : trivialFib _ ((P.preservesSlots.pull C).map f) := by
    refine ((trivialFib _).arrow_mk_iso_iff (Arrow.isoMk (iso X) (iso Y) ?_)).mp
      (matchingTrivialFib_pull h Q.preservesSlots)
    exact SplitDiagram.Hom.ext (funext fun _ => f.natural _)
  change matchingTrivialFib _ _ _ at k
  exact k ⟨𝟭 _, PreservesSlots.id _⟩

namespace SmallSlotModel
variable (r : SmallSlotModel J)

/-- Track transported via a small cut. -/
@[implicit_reducible]
def track : HasCofFactorization (SplitDiagram J C) :=
  have := r.colimits C
  TransportedFactorization.hasCofFactorization (r.restrict C).asEquivalence

lemma trivialFib_iff {X Y : SplitDiagram J C} (f : X ⟶ Y) :
    letI := track r (C := C)
    trivialFib _ f ↔ matchingTrivialFib J C f := by
  have := r.colimits C
  exact (TransportedFactorization.trivialFib_iff _ f).trans
    (r.preservesSlots.matchingTrivialFib_pull_iff f)

omit [MatchingAcyclicity C] [PreservesFiniteLimits (colim (J := ℕ) (C := C))]
  [PreservesColimitsOfShape ℕ (MonoidalCategory.tensor C)]
  [HasColimitsOfSize.{0, 0} C] in
lemma involution_matchingTrivialFib (t : MonoidalInvolution C) (i : CutInvolution J)
    (h : t.toInvolutionData.Preserves (trivialFib C)) (hi : PreservesSlots i.swap)
    {X Y : SplitDiagram J C} (f : X ⟶ Y) (k : matchingTrivialFib _ _ f) :
    matchingTrivialFib _ _ ((t.diagramInvolution i).R.map f) := by
  intro I _ P
  have w :=
    t.matchingTrivialFib_post h (matchingTrivialFib_pull (matchingTrivialFib_pull k hi)
        P.preservesSlots)
  exact w ⟨𝟭 _, PreservesSlots.id _⟩

lemma preserves_trivialFib (t : MonoidalInvolution C) (i : CutInvolution J)
    (h : t.toInvolutionData.Preserves (trivialFib C)) (hi : PreservesSlots i.swap) :
    letI := track r (C := C)
    (t.diagramInvolution i).Preserves (trivialFib (SplitDiagram J C)) := by
  let := track r (C := C)
  intro X Y f k
  exact (trivialFib_iff r _).mpr (involution_matchingTrivialFib t i h hi f
      ((trivialFib_iff r _).mp k))

variable [Relative C]

lemma cofCategory [CofCategory C] : letI := track r (C := C); CofCategory (SplitDiagram J C) := by
  have := r.colimits C
  exact TransportedFactorization.cofCategory (r.restrict C).asEquivalence fun _ _
    f => (r.weakEq_restrict_iff f).symm

end SmallSlotModel

end track

namespace SmallSlotModel

variable (r : SmallSlotModel J) (s : SmallSlotModel K)

structure LiftedRestriction (R : SplitDiagram K C ⥤ SplitDiagram J C) where
  map : r.Index ⥤ s.Index
  preservesSlots : PreservesSlots map
  square : R ⋙ r.restrict C ≅ s.restrict C ⋙ preservesSlots.pull C

namespace LiftedRestriction
variable [HasColimitsOfSize.{0, 0} C]
variable {r s} {R : SplitDiagram K C ⥤ SplitDiagram J C}
variable (x : r.LiftedRestriction s R)

def splitExtension : SplitDiagram J C ⥤ SplitDiagram K C :=
  r.restrict C ⋙ x.preservesSlots.splitExtension C ⋙ (s.restrict C).inv

def adj : x.splitExtension ⊣ R :=
  ((r.restrict C).asEquivalence.toAdjunction.comp
    ((x.preservesSlots.splitExtensionAdj C).comp (s.restrict C).asEquivalence.symm.toAdjunction)).ofNatIsoRight
    (Functor.isoWhiskerRight x.square.symm _ ≪≫
      Functor.isoWhiskerLeft R (r.restrict C).asEquivalence.unitIso.symm)

end LiftedRestriction

variable (C)

lemma inv_projectiveCof [HasColimitsOfSize.{0, 0} C] [HasCofFactorization C]
    {X Y : SplitDiagram r.Index C} {f : X ⟶ Y} (h : underlyingCof _ C f) :
    projectiveCof J C ((r.restrict C).inv.map f) := by
  let e := (r.restrict C).asEquivalence.counitIso
  rw [← r.underlyingCof_restrict]
  change underlyingCof r.Index C (((r.restrict C).inv ⋙ r.restrict C).map f)
  exact ((underlyingCof _ _).arrow_mk_iso_iff
    (Arrow.isoMk (e.app X) (e.app Y) (e.hom.naturality f).symm)).mpr h

lemma homotopical_inv [Relative C] :
    Homotopical (r.restrict C).inv := by
  let e := (r.restrict C).asEquivalence.counitIso
  intro X Y f w
  rw [← r.weakEq_restrict_iff]
  change WeakEq (((r.restrict C).inv ⋙ r.restrict C).map f)
  erw [← (WeakEq.iso (e.hom.app Y)).left, e.hom.naturality]
  exact (WeakEq.iso _).comp w

namespace LiftedRestriction
variable {C r s} [HasColimitsOfSize.{0, 0} C] [HasCofFactorization C]
variable {R : SplitDiagram K C ⥤ SplitDiagram J C} (x : r.LiftedRestriction s R)
variable {X Y : SplitDiagram J C} {f : X ⟶ Y}

lemma projectiveCof_splitExtension (h : projectiveCof J C f) :
    projectiveCof K C (x.splitExtension.map f) :=
  s.inv_projectiveCof C (x.preservesSlots.underlyingCof_splitExtension
      ((r.underlyingCof_restrict _).mpr h))

lemma trivial_splitExtension [Relative C] [CofCategory C] (h : projectiveCof J C f) (w : WeakEq f) :
    WeakEq (x.splitExtension.map f) :=
  s.homotopical_inv C
    (x.preservesSlots.trivial_splitExtension ((r.underlyingCof_restrict _).mpr h)
        ((r.weakEq_restrict_iff _).mpr w))

end LiftedRestriction
end SmallSlotModel

end

end OAI.CategoryTheory.DG
