import OAI.CategoryTheory.DG.MonoidalInvolution
import OAI.CategoryTheory.DG.RestrictionEquivalence

/-!
A small equivalent diagram shape transfers colimits and equivariant factorizations to an essentially
small shape.
-/

namespace OAI.CategoryTheory.DG

noncomputable section

set_option backward.isDefEq.respectTransparency false

open _root_.CategoryTheory Functor Category Limits

universe v v' u u'

structure SmallSlotModel (J : Type u) [Category.{v} J] [HasProjections J] where
  Index : Type
  [cat : SmallCategory Index]
  [projections : HasProjections Index]
  inclusion : Index ⥤ J
  [equiv : inclusion.IsEquivalence]
  preservesSlots : PreservesSlots inclusion

attribute [instance] SmallSlotModel.cat SmallSlotModel.projections SmallSlotModel.equiv

variable {J : Type u} [Category.{v} J] [HasProjections J]

namespace SmallSlotModel
variable (r : SmallSlotModel J) (C : Type u') [Category.{v'} C]
  [MonoidalCategory C] [SymmetricCategory C]

def restrict := r.preservesSlots.pull C

instance : (r.restrict C).IsEquivalence :=
  r.preservesSlots.isEquivalence_pull

include r in
theorem colimits [HasColimitsOfSize.{0, 0} C] : HasColimitsOfSize.{0, 0} (SplitDiagram J C) where
  has_colimits_of_shape _ _ := Adjunction.hasColimitsOfShape_of_equivalence (r.restrict C)

end SmallSlotModel

open MorphismProperty

section Equivalence

variable {C : Type u} [Category.{v} C]
  {D : Type u'} [Category.{v'} D]
  (F : C ⥤ D) [F.IsEquivalence]
  (M N : MorphismProperty D)

omit [F.IsEquivalence] in
lemma reflects_lifting [F.Full] [F.Faithful]
    {A B X Y : C} {i : A ⟶ B} {p : X ⟶ Y}
    (h : HasLiftingProperty (F.map i) (F.map p)) :
    HasLiftingProperty i p := by
  constructor
  intro _ _ s
  exact ⟨⟨⟨F.preimage (s.map F).lift,
    F.map_injective (by simp), F.map_injective (by simp)⟩⟩⟩

end Equivalence

lemma PreservesSlots.isEquivalence_activeCat
    {K : Type u'} [Category.{v'} K] [HasProjections K]
    {F : J ⥤ K} (h : PreservesSlots F) [F.IsEquivalence] :
    h.activeCat.IsEquivalence where
  faithful := ⟨fun e => ActiveCat.Hom.ext (F.map_injective (congrArg ActiveCat.Hom.underlying e))⟩
  full := ⟨fun f => by
    refine ⟨⟨F.preimage f.underlying, ?_⟩, ActiveCat.Hom.ext (F.map_preimage _)⟩
    intro s
    rw [← mem_live, ← h.mem_live_map, map_preimage]
    exact f.active _⟩
  essSurj := ⟨fun x =>
    let e := F.objObjPreimageIso x.underlying
    ⟨⟨_⟩, ⟨⟨⟨e.hom, .fromIso _⟩, ⟨e.inv, .fromIso _⟩,
      ActiveCat.Hom.ext e.hom_inv_id, ActiveCat.Hom.ext e.inv_hom_id⟩⟩⟩⟩

namespace SplitDiagram

variable (J) (C : Type u') [Category.{v'} C]
  [MonoidalCategory C] [SymmetricCategory C] [HasCofFactorization C]

def projectiveCof : MorphismProperty (SplitDiagram J C) :=
  ((trivialFib C).functorCategory (ActiveCat J)).llp.inverseImage (forget J C)

instance : (projectiveCof J C).IsMultiplicative := by unfold projectiveCof; infer_instance

instance : (projectiveCof J C).RespectsIso := by unfold projectiveCof; infer_instance

variable {J C}
variable {K : Type*} [Category* K] [HasProjections K] {F : K ⥤ J}

lemma projectiveCof_pull_iff (h : PreservesSlots F) [F.IsEquivalence]
    {X Y : SplitDiagram J C} (f : X ⟶ Y) :
    projectiveCof K C ((h.pull C).map f) ↔ projectiveCof J C f := by
  have := h.isEquivalence_activeCat
  let e := (h.activeCat.asEquivalence.congrLeft (E := C)).symm
  constructor
  · intro hf _ _ p hp
    exact reflects_lifting e.functor (hf _ (fun x => hp (h.activeCat.obj x)))
  · intro hf _ _ p hp
    exact (e.toAdjunction.hasLiftingProperty_iff ((forget J C).map f) p).mpr
      (hf _ (fun x => hp (h.activeCat.inv.obj x)))

lemma projectiveCof_small {S : Type} [SmallCategory S] [HasProjections S]
    [HasColimitsOfSize.{0, 0} C] :
    projectiveCof S C = underlyingCof S C := by
  have eq : (trivialFib C).functorCategory (ActiveCat S) = trivialFib (ActiveCat S ⥤ C) := by
    ext _ _ f; exact (trivialFib_iff_app f).symm
  unfold projectiveCof
  rw [eq]
  rfl

lemma preserves_projectiveCof (t : MonoidalInvolution C) (i : CutInvolution J)
    (h : t.toInvolutionData.Preserves (trivialFib C)) :
    (t.diagramInvolution i).Preserves (projectiveCof J C) := by
  let s := InvolutionData.strict i.preservesCuts.activeCat (by
    suffices ∀ (F : J ⥤ J) (p : PreservesCuts F), F = 𝟭 _ → p.activeCat = 𝟭 _ from
      this _ (i.preservesCuts.comp i.preservesCuts) i.sq
    rintro _ _ rfl; rfl)
  exact fun _ _ f hf => (h.diagramInvolution _ s).llp ((forget J C).map f) hf

end SplitDiagram

namespace SmallSlotModel
open SplitDiagram

variable (r : SmallSlotModel J)
  {C : Type u'} [Category.{v'} C]
  [MonoidalCategory C] [SymmetricCategory C] [HasCofFactorization C]
  [HasColimitsOfSize.{0, 0} C]

lemma underlyingCof_restrict {X Y : SplitDiagram J C} (f : X ⟶ Y) :
    underlyingCof r.Index C ((r.restrict C).map f) ↔ projectiveCof J C f := by
  rw [← projectiveCof_small]
  exact projectiveCof_pull_iff r.preservesSlots f

lemma projectiveCof_induced :
    projectiveCof J C = (underlyingCof r.Index C).inverseImage (r.restrict C) := by
  ext _ _ f
  exact (r.underlyingCof_restrict f).symm

include r

lemma cellular_projectiveCof : Cellular (projectiveCof J C) := by
  have := r.colimits C
  rw [r.projectiveCof_induced]
  exact cellular_underlyingCof.pull (fun _ _ _ => inferInstance)

end SmallSlotModel

namespace SplitDiagram

variable {C : Type u'} [Category.{v'} C]
  [MonoidalCategory C] [SymmetricCategory C] [HasCofFactorization C]
  [HasInitial (SplitDiagram J C)]

def ProjectivelyCofibrant (X : SplitDiagram J C) :=
  projectiveCof J C (initial.to X)

theorem projectivelyCofibrant_iff {A X : SplitDiagram J C} (h : IsInitial A) (i : A ⟶ X) :
    ProjectivelyCofibrant X ↔ projectiveCof J C i := by
  rw [← (projectiveCof J C).cancel_left_of_respectsIso
    (initialIsInitial.uniqueUpToIso h).hom, initial.hom_ext (_ ≫ i) (initial.to X)]
  rfl

lemma projectivelyCofibrant_pull_iff
    {K : Type*} [Category* K] [HasProjections K]
    [HasInitial (SplitDiagram K C)] {F : K ⥤ J} (h : PreservesSlots F)
    [F.IsEquivalence] (X : SplitDiagram J C) :
    ProjectivelyCofibrant (h.pullObj X) ↔ ProjectivelyCofibrant X := by
  have := h.isEquivalence_pull (C := C)
  exact (projectivelyCofibrant_iff (initialIsInitial.isInitialObj (h.pull C) _)
    ((h.pull C).map (initial.to X))).trans (projectiveCof_pull_iff h _)

lemma underlyingCofibrant_iff_projectivelyCofibrant {S : Type} [SmallCategory S] [HasProjections S]
    [HasColimitsOfSize.{0, 0} C] (X : SplitDiagram S C) :
    UnderlyingCofibrant X ↔ ProjectivelyCofibrant X := by
  rw [ProjectivelyCofibrant, projectiveCof_small]
  rfl

end SplitDiagram

end

end OAI.CategoryTheory.DG
