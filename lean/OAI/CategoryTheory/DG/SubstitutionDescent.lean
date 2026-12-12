import OAI.CategoryTheory.DG.FiberContraction
import OAI.CategoryTheory.DG.MonoidalInvolution
import OAI.CategoryTheory.DG.NullarySlices
import OAI.CategoryTheory.DG.PrismReflector
import OAI.CategoryTheory.DG.PrismWeights

/-!
Local descent for substitutions yields a derived reflection whose unit is a weak equivalence on
local diagrams.
-/

namespace OAI.CategoryTheory.DG

noncomputable section

set_option backward.isDefEq.respectTransparency false

open _root_.CategoryTheory Functor Category

open Function Grothendieck

variable {J K L : Type} [SmallCategory J] [SmallCategory K] [SmallCategory L]
  [HasProjections J] [HasProjections K] [HasProjections L]

structure LocalDescent (m : SplitPrismAction J) (n : SplitPrismAction K) (u : J ⥤ K) : Prop where
  preservesSlots : PreservesSlots u
  surj : Surjective u.obj
  commutes : m.toPrismAction.Commutes n.toPrismAction u
  fullyFaithfulWeights : m.toPrismAction.WeightFF u
  fullyFaithfulWeights_activeCat : m.activeCat.WeightFF preservesSlots.toPreservesCuts.activeCat
  src : AsphericNullary J
  tgt : AsphericNullary K
  nullaryInitial : preservesSlots.toPreservesCuts.NullaryInitial

namespace LocalDescent
variable {m : SplitPrismAction J} {n : SplitPrismAction K} {o : SplitPrismAction L}
  {u : J ⥤ K} {v : K ⥤ L} (e : LocalDescent m n u)

abbrev activeCat := e.preservesSlots.toPreservesCuts.activeCat

lemma surj_activeCat : Surjective e.activeCat.obj := by
  rintro ⟨y⟩
  obtain ⟨x, rfl⟩ := e.surj y
  exact ⟨⟨x⟩, rfl⟩

lemma commutes_activeCat : m.activeCat.Commutes n.activeCat e.activeCat :=
  SplitPrismAction.commutes_activeCat e.commutes e.preservesSlots.toPreservesCuts

set_option maxHeartbeats 500000 in
include e in
lemma comp (f : LocalDescent n o v) : LocalDescent m o (u ⋙ v) where
  preservesSlots := e.preservesSlots.comp f.preservesSlots
  surj := f.surj.comp e.surj
  commutes := e.commutes.comp f.commutes
  fullyFaithfulWeights := e.fullyFaithfulWeights.seq e.commutes f.fullyFaithfulWeights
  fullyFaithfulWeights_activeCat := e.fullyFaithfulWeights_activeCat.seq e.commutes_activeCat f.fullyFaithfulWeights_activeCat
  src := e.src
  tgt := f.tgt
  nullaryInitial := e.nullaryInitial.comp f.nullaryInitial

end LocalDescent

namespace TermContraction
variable {C D : Topology.Prismᵒᵖ → Type}
  [∀ p, SubstitutionSystem.{0} (C p)] [∀ p, SubstitutionSystem.{0} (D p)] [IndexedSubstitution C]
    [IndexedSubstitution D]
  {d : IndexedSubstitution.Map C D (𝟭 _)} (a : TermContraction d)
include a

lemma localDescent :
    LocalDescent (splitPrismAction (IndexedSubstitution.indexedCat C))
      (splitPrismAction (IndexedSubstitution.indexedCat D)) d.totalMap where
  preservesSlots := d.strictOnSlots.preservesSlots
  surj := a.surj
  commutes := d.change.commutes_prismAction
  fullyFaithfulWeights := a.fullyFaithfulWeights
  fullyFaithfulWeights_activeCat := a.fullyFaithfulWeights_activeCat
  src := TotalContext.asphericNullary C
  tgt := TotalContext.asphericNullary D
  nullaryInitial := d.nullaryInitial_iff.mpr (.left_adjoint _)

lemma localDescent_ordered [∀ p, InputOrder (C p)] [∀ p, InputOrder (D p)] [OrderPreservingFamily C]
    [OrderPreservingFamily D]
    (k : ∀ p, (d.map p).PreservesOrder) :
    LocalDescent (splitPrismAction (preservesOrderedContexts C).restriction)
      (splitPrismAction (preservesOrderedContexts D).restriction) (d.orderedTotalMap k) where
  preservesSlots := (d.orderedStrictOnSlots k).preservesSlots
  surj := a.surj_ordered k
  commutes := (d.orderedChange k).commutes_prismAction
  fullyFaithfulWeights := a.fullyFaithfulWeights_ordered k
  fullyFaithfulWeights_activeCat := a.fullyFaithfulWeights_ordered_activeCat k
  src := OrderedTotalContext.asphericNullary C
  tgt := OrderedTotalContext.asphericNullary D
  nullaryInitial := (d.nullaryInitial_ordered_iff k).mpr (.left_adjoint _)

end TermContraction

namespace ConstantIndex

lemma localDescent (h : UniqueNullary J) :
    LocalDescent (splitPrismAction (base J)) (SplitPrismAction.constant J)
      (drop Topology.Prismᵒᵖ J) where
  preservesSlots := (strictOnSlots Topology.Prismᵒᵖ J).preservesSlots
  surj := surj J
  commutes := commutes J
  fullyFaithfulWeights := fullyFaithfulWeights J
  fullyFaithfulWeights_activeCat := fullyFaithfulWeights_activeCat J
  src := Grothendieck.asphericNullary _ (fun _ => h)
  tgt := h.asphericNullary
  nullaryInitial := (Grothendieck.nullaryInitial_to_uniqueNullary_iff (fun _ => h) h _).mpr PrismAction.asphericPrism

end ConstantIndex

end

end OAI.CategoryTheory.DG

namespace OAI.CategoryTheory.DG

noncomputable section

set_option backward.isDefEq.respectTransparency false

open _root_.CategoryTheory Functor Category

open SplitDiagram Limits
universe v u

variable {J K : Type} [SmallCategory J] [HasProjections J] [SmallCategory K] [HasProjections K]
    {m : SplitPrismAction J} {n : SplitPrismAction K} {u : J ⥤ K} (e : LocalDescent m n u)

variable {C : Type u} [Category.{v} C] [Relative C]

namespace LocalDescent

variable [Finality C]
section
variable [Saturated C] [ExtendsLeft C] [PointwiseConservative C] [HasPresheafModels C]

lemma localDiagramEquiv_activeCat :
    LocalDiagramEquiv C m.activeCat.entries n.activeCat.entries e.activeCat := by
  let : e.activeCat.EssSurj :=
    ⟨fun y => by obtain ⟨x, rfl⟩ := e.surj_activeCat y; exact ⟨x, ⟨Iso.refl _⟩⟩⟩
  exact e.fullyFaithfulWeights_activeCat.localDiagramEquiv e.commutes_activeCat m.real_activeCat
    n.real_activeCat
    (fun _ _ => res_detects_essSurj e.activeCat)

end

variable [MonoidalCategory C] [SymmetricCategory C]
    [HasCofFactorization C] [HasColimitsOfSize.{0, 0} C] [CofCategory C] [CofibrantUnit C]

lemma initialLan : e.preservesSlots.InitialLan C := e.src.initialLan e.tgt e.nullaryInitial

variable [HasLimitsOfSize.{0, 0} C] [MatchingAcyclicity C] [LeftProper C]

abbrev derivedReflection : PrismExtension C e.preservesSlots.toPreservesCuts n.activeCat :=
  n.prismExtension C e.preservesSlots e.initialLan

omit [HasLimitsOfSize.{0, 0} C] [MatchingAcyclicity C] in
lemma unit_weakEq_of_isLocal [HasPresheafModels C] {X : SplitDiagram J C}
    (h : X.UnderlyingCofibrant) (hx : m.activeCat.IsLocal X.activeCat)
    (hy : n.activeCat.IsLocal ((e.preservesSlots.splitExtension C).obj X).activeCat) :
    WeakEq ((e.preservesSlots.splitExtensionAdj C).unit.app X) :=
  (weakEq_iff_derivedForget _).mpr <|
    (e.fullyFaithfulWeights_activeCat.unit (h.isLan e.preservesSlots e.initialLan)).isIso hx
      (hy.res e.commutes_activeCat)

omit [HasLimitsOfSize.{0, 0} C] [MatchingAcyclicity C] in
lemma unit_weakEq (e : LocalDescent m (SplitPrismAction.constant K) u)
    [HasPresheafModels C] {X : SplitDiagram J C} (h : X.UnderlyingCofibrant)
      (hx : m.activeCat.IsLocal X.activeCat) :
    WeakEq ((e.preservesSlots.splitExtensionAdj C).unit.app X) :=
  e.unit_weakEq_of_isLocal h hx (PrismAction.isLocal_trivialAction _)

variable [PreservesFiniteLimits (colim (J := ℕ) (C := C))]
    [PreservesColimitsOfShape ℕ (MonoidalCategory.tensor C)] [HasPresheafModels C]

lemma exists_lift (X : SplitDiagram J C) (h : m.activeCat.IsLocal X.activeCat) :
    ∃ (Y : SplitDiagram K C) (f : (replacement J C).obj X ⟶ e.preservesSlots.pullObj Y),
      Y.UnderlyingCofibrant ∧ Y.Cofibrant ∧ WeakEq f := by
  let A := e.derivedReflection.E.obj X
  let g : (replacement J C).obj X ⟶ e.preservesSlots.pullObj A := e.derivedReflection.unitLeg.app X
  have wg : WeakEq g := e.derivedReflection.weakEq_unitLeg e.localDiagramEquiv_activeCat h.inverts
  have w := matchingTrivialFib_pull (matchingTrivialFib_augmentation A) e.preservesSlots
  obtain ⟨f, r⟩ := (SplitDiagram.cofibrant_replacement X).lift w g
  exact ⟨_, f, underlyingCofibrant_replacement _, SplitDiagram.cofibrant_replacement _,
      (matchingTrivialFib_weakEq w).left.mp (r.symm ▸ wg)⟩

end LocalDescent

end

end OAI.CategoryTheory.DG
